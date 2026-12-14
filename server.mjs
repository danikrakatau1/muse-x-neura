import http from "node:http";
import { createRequire } from "node:module";
import path from "node:path";
import fs from "node:fs";
import crypto from "node:crypto";
import zlib from "node:zlib";
import { fileURLToPath } from "node:url";
import express from "express";
import { scramjetPath } from "@mercuryworkshop/scramjet/path";
import { server as wisp } from "@mercuryworkshop/wisp-js/server";

const require = createRequire(import.meta.url);
const __dirname = path.dirname(fileURLToPath(import.meta.url));
const dirOf = (specifier) => path.dirname(require.resolve(specifier));

/* ---------- Fase 3: loker akun sisi server ----------
   Vault terenkripsi AES-256-GCM (key dari password via scrypt),
   sesi server-side in-memory dengan idle 2 jam, auth berlapis:
   Google OAuth (email allowlist) -> kode 6 digit via Telegram ->
   password loker. Wiring Scramjet/prefix/SW tidak diubah. */

const PREFIX = "/muse-x-neura";
const IDLE_MS = 30 * 24 * 60 * 60 * 1000;
const CODE_TTL_MS = 10 * 60 * 1000;
const CODE_COOLDOWN_MS = 60 * 1000;
const CODE_MAX_ATTEMPTS = 5;
const UNLOCK_MAX_ATTEMPTS = 10;
const SESSION_COOKIE = "mxa_sid";
const VAULT_PATH = path.join(__dirname, "data", "vault.enc");
const SCRYPT = { N: 32768, r: 8, p: 1, keylen: 32, maxmem: 128 * 1024 * 1024 };

function loadEnv() {
  const env = {};
  try {
    const raw = fs.readFileSync(path.join(__dirname, ".env"), "utf8");
    for (const line of raw.split(/\r?\n/)) {
      const m = /^\s*([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.*)\s*$/.exec(line);
      if (!m) continue;
      let v = m[2];
      if ((v.startsWith('"') && v.endsWith('"')) || (v.startsWith("'") && v.endsWith("'"))) {
        v = v.slice(1, -1);
      }
      env[m[1]] = v;
    }
  } catch (e) { /* .env absent: auth stays unconfigured, vault locked */ }
  return env;
}
const ENV = loadEnv();
const GOOGLE_CLIENT_ID = (ENV.GOOGLE_CLIENT_ID || "").trim();
const GOOGLE_CLIENT_SECRET = (ENV.GOOGLE_CLIENT_SECRET || "").trim();
const TELEGRAM_BOT_TOKEN = (ENV.TELEGRAM_BOT_TOKEN || "").trim();
const TELEGRAM_CHAT_ID = (ENV.TELEGRAM_CHAT_ID || "").trim();
const ALLOWED_EMAIL = (ENV.ALLOWED_EMAIL || "danikrakatau@gmail.com").trim().toLowerCase();
const googleConfigured = Boolean(GOOGLE_CLIENT_ID && GOOGLE_CLIENT_SECRET);
const telegramConfigured = Boolean(TELEGRAM_BOT_TOKEN && TELEGRAM_CHAT_ID);

/* ---------- Vault crypto ---------- */
function deriveKey(password, salt) {
  return crypto.scryptSync(password, salt, SCRYPT.keylen, {
    N: SCRYPT.N, r: SCRYPT.r, p: SCRYPT.p, maxmem: SCRYPT.maxmem,
  });
}
function vaultExists() {
  try { return fs.statSync(VAULT_PATH).isFile(); } catch (e) { return false; }
}
function encryptVault(key, salt, vaultObj) {
  const iv = crypto.randomBytes(12);
  const cipher = crypto.createCipheriv("aes-256-gcm", key, iv);
  const data = Buffer.concat([
    cipher.update(Buffer.from(JSON.stringify(vaultObj), "utf8")),
    cipher.final(),
  ]);
  return {
    v: 1,
    kdf: "scrypt",
    salt: salt.toString("base64"),
    iv: iv.toString("base64"),
    tag: cipher.getAuthTag().toString("base64"),
    data: data.toString("base64"),
  };
}
function decryptVault(key, envelope) {
  const decipher = crypto.createDecipheriv(
    "aes-256-gcm", key, Buffer.from(envelope.iv, "base64")
  );
  decipher.setAuthTag(Buffer.from(envelope.tag, "base64"));
  const plain = Buffer.concat([
    decipher.update(Buffer.from(envelope.data, "base64")),
    decipher.final(),
  ]);
  return JSON.parse(plain.toString("utf8"));
}
function readEnvelope() {
  return JSON.parse(fs.readFileSync(VAULT_PATH, "utf8"));
}
function writeVault(key, salt, vaultObj) {
  fs.mkdirSync(path.dirname(VAULT_PATH), { recursive: true, mode: 0o700 });
  const tmp = VAULT_PATH + ".tmp";
  fs.writeFileSync(tmp, JSON.stringify(encryptVault(key, salt, vaultObj)), { mode: 0o600 });
  fs.renameSync(tmp, VAULT_PATH);
}
function loadVault(session) {
  const envelope = readEnvelope();
  const vault = decryptVault(session.key, envelope);
  if (!vault || !Array.isArray(vault.accounts)) return { version: 1, accounts: [], deleted: [] };
  if (!Array.isArray(vault.deleted)) vault.deleted = [];
  return vault;
}
const TOMBSTONE_MAX = 500;
function addTombstone(vault, id) {
  vault.deleted = (vault.deleted || []).filter((d) => d && d.id !== id);
  vault.deleted.push({ id, deletedAt: Date.now() });
  if (vault.deleted.length > TOMBSTONE_MAX) {
    vault.deleted = vault.deleted.slice(-TOMBSTONE_MAX);
  }
}
function isTombstoned(vault, id) {
  return (vault.deleted || []).some((d) => d && d.id === id);
}

/* ---------- Sessions (in-memory) ---------- */
const sessions = new Map();

function newSession() {
  const sid = crypto.randomBytes(32).toString("hex");
  const s = {
    sid,
    googleEmail: null,
    codeVerified: false,
    unlocked: false,
    key: null,
    salt: null,
    codeHash: null,
    codeExpires: 0,
    codeAttempts: 0,
    lastCodeSentAt: 0,
    unlockAttempts: 0,
    oauthState: null,
    createdAt: Date.now(),
    lastActivity: Date.now(),
  };
  sessions.set(sid, s);
  return s;
}
function destroySession(s) {
  if (!s) return;
  if (s.key) { try { s.key.fill(0); } catch (e) {} s.key = null; }
  sessions.delete(s.sid);
}
function parseCookies(req) {
  const out = {};
  const raw = req.headers.cookie || "";
  for (const part of raw.split(";")) {
    const i = part.indexOf("=");
    if (i < 0) continue;
    out[part.slice(0, i).trim()] = decodeURIComponent(part.slice(i + 1).trim());
  }
  return out;
}
function getSession(req) {
  const sid = parseCookies(req)[SESSION_COOKIE];
  if (!sid) return null;
  const s = sessions.get(sid);
  if (!s) return null;
  if (Date.now() - s.lastActivity > IDLE_MS) {
    destroySession(s);
    return null;
  }
  return s;
}
function touch(s) { s.lastActivity = Date.now(); }
function setSessionCookie(req, res, s) {
  const secure = (req.headers["x-forwarded-proto"] || "").split(",")[0].trim() === "https";
  const attrs = [
    `${SESSION_COOKIE}=${s.sid}`,
    `Path=${PREFIX}`,
    "HttpOnly",
    "SameSite=Lax",
    `Max-Age=${Math.floor(IDLE_MS / 1000)}`,
  ];
  if (secure) attrs.push("Secure");
  res.setHeader("Set-Cookie", attrs.join("; "));
}
function clearSessionCookie(res) {
  res.setHeader("Set-Cookie", `${SESSION_COOKIE}=; Path=${PREFIX}; HttpOnly; SameSite=Lax; Max-Age=0`);
}
setInterval(() => {
  const now = Date.now();
  for (const s of [...sessions.values()]) {
    if (now - s.lastActivity > IDLE_MS) destroySession(s);
  }
}, 60 * 1000).unref();

function publicBase(req) {
  if (ENV.PUBLIC_BASE) return ENV.PUBLIC_BASE.replace(/\/$/, "");
  const proto = (req.headers["x-forwarded-proto"] || "http").split(",")[0].trim();
  const host = req.headers["x-forwarded-host"] || req.headers.host || "localhost";
  return `${proto}://${host}${PREFIX}`;
}
function noStore(res) { res.setHeader("Cache-Control", "no-store"); }
function requireUnlocked(req, res) {
  const s = getSession(req);
  if (!s || !s.unlocked || !s.key) {
    noStore(res);
    res.status(401).json({ error: "unauthorized" });
    return null;
  }
  touch(s);
  return s;
}
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

const app = express();
app.use((req,res,next)=>{if(req.url.startsWith(PREFIX+"/"))req.url=req.url.slice(PREFIX.length);else if(req.url===PREFIX)req.url="/";next();});
app.disable("x-powered-by");

app.use((_req, res, next) => {
  res.setHeader("Cross-Origin-Opener-Policy", "same-origin");
  res.setHeader("Cross-Origin-Embedder-Policy", "require-corp");
  next();
});
app.use(express.json({ limit: "5mb" }));

/* ---------- Auth endpoints ---------- */
app.get("/auth/status", (req, res) => {
  noStore(res);
  const s = getSession(req);
  res.json({
    googleConfigured,
    telegramConfigured,
    vaultExists: vaultExists(),
    googleEmail: s ? s.googleEmail : null,
    codeVerified: s ? s.codeVerified : false,
    unlocked: s ? s.unlocked : false,
  });
});

app.get("/auth/google", (req, res) => {
  noStore(res);
  if (!googleConfigured) {
    return res.status(503).json({ error: "google_not_configured" });
  }
  let s = getSession(req);
  if (!s) s = newSession();
  s.oauthState = crypto.randomBytes(16).toString("hex");
  touch(s);
  setSessionCookie(req, res, s);
  const params = new URLSearchParams({
    client_id: GOOGLE_CLIENT_ID,
    redirect_uri: publicBase(req) + "/auth/google/callback",
    response_type: "code",
    scope: "openid email",
    state: s.oauthState,
    access_type: "online",
    prompt: "select_account",
  });
  res.redirect("https://accounts.google.com/o/oauth2/v2/auth?" + params.toString());
});

app.get("/auth/google/callback", async (req, res) => {
  noStore(res);
  const fail = (code) => res.redirect(PREFIX + "/?authError=" + code);
  const s = getSession(req);
  const { code, state } = req.query;
  if (!s || !code || !state || state !== s.oauthState) return fail("state");
  s.oauthState = null;
  try {
    const tokenRes = await fetch("https://oauth2.googleapis.com/token", {
      method: "POST",
      headers: { "Content-Type": "application/x-www-form-urlencoded" },
      body: new URLSearchParams({
        code: String(code),
        client_id: GOOGLE_CLIENT_ID,
        client_secret: GOOGLE_CLIENT_SECRET,
        redirect_uri: publicBase(req) + "/auth/google/callback",
        grant_type: "authorization_code",
      }).toString(),
    });
    if (!tokenRes.ok) return fail("oauth");
    const tokens = await tokenRes.json();
    if (!tokens.id_token) return fail("oauth");
    const infoRes = await fetch(
      "https://oauth2.googleapis.com/tokeninfo?id_token=" + encodeURIComponent(tokens.id_token)
    );
    if (!infoRes.ok) return fail("oauth");
    const info = await infoRes.json();
    const email = String(info.email || "").toLowerCase();
    const verified = info.email_verified === true || info.email_verified === "true";
    if (info.aud !== GOOGLE_CLIENT_ID || !verified || !email) return fail("oauth");
    if (email !== ALLOWED_EMAIL) {
      destroySession(s);
      clearSessionCookie(res);
      return fail("email");
    }
    s.googleEmail = email;
    touch(s);
    setSessionCookie(req, res, s);
    return res.redirect(PREFIX + "/");
  } catch (e) {
    return fail("oauth");
  }
});

app.post("/auth/code/send", async (req, res) => {
  noStore(res);
  const s = getSession(req);
  if (!s || !s.googleEmail) return res.status(401).json({ error: "google_required" });
  if (!telegramConfigured) return res.status(503).json({ error: "telegram_not_configured" });
  const now = Date.now();
  if (now - s.lastCodeSentAt < CODE_COOLDOWN_MS) {
    return res.status(429).json({ error: "cooldown", retryAfter: Math.ceil((CODE_COOLDOWN_MS - (now - s.lastCodeSentAt)) / 1000) });
  }
  const code = String(crypto.randomInt(0, 1000000)).padStart(6, "0");
  s.codeHash = crypto.createHash("sha256").update(code).digest("hex");
  s.codeExpires = now + CODE_TTL_MS;
  s.codeAttempts = 0;
  s.lastCodeSentAt = now;
  touch(s);
  try {
    const r = await fetch(`https://api.telegram.org/bot${TELEGRAM_BOT_TOKEN}/sendMessage`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({
        chat_id: TELEGRAM_CHAT_ID,
        text: `Kode masuk Muse X Neura: ${code}\nBerlaku 10 menit. Abaikan pesan ini bila bukan kamu yang meminta.`,
      }),
    });
    if (!r.ok) return res.status(502).json({ error: "telegram_failed" });
  } catch (e) {
    return res.status(502).json({ error: "telegram_failed" });
  }
  return res.json({ ok: true });
});

app.post("/auth/code/verify", (req, res) => {
  noStore(res);
  const s = getSession(req);
  if (!s || !s.googleEmail) return res.status(401).json({ error: "google_required" });
  const code = String((req.body && req.body.code) || "").trim();
  if (!s.codeHash || Date.now() > s.codeExpires) {
    return res.status(400).json({ error: "code_expired" });
  }
  if (s.codeAttempts >= CODE_MAX_ATTEMPTS) {
    s.codeHash = null;
    return res.status(429).json({ error: "too_many_attempts" });
  }
  const hash = crypto.createHash("sha256").update(code).digest("hex");
  const ok = crypto.timingSafeEqual(Buffer.from(hash), Buffer.from(s.codeHash));
  if (!ok) {
    s.codeAttempts++;
    return res.status(401).json({ error: "wrong_code" });
  }
  s.codeHash = null;
  s.codeVerified = true;
  touch(s);
  return res.json({ ok: true });
});

app.post("/auth/unlock", async (req, res) => {
  noStore(res);
  const s = getSession(req);
  if (!s || !s.googleEmail || !s.codeVerified) {
    return res.status(401).json({ error: "auth_incomplete" });
  }
  const password = String((req.body && req.body.password) || "");
  if (!password) return res.status(400).json({ error: "password_required" });
  touch(s);
  try {
    if (!vaultExists()) {
      if (password.length < 8) return res.status(400).json({ error: "password_too_short" });
      const salt = crypto.randomBytes(16);
      const key = deriveKey(password, salt);
      writeVault(key, salt, { version: 1, accounts: [], deleted: [] });
      s.key = key;
      s.salt = salt;
      s.unlocked = true;
      s.unlockAttempts = 0;
      setSessionCookie(req, res, s);
      return res.json({ ok: true, created: true });
    }
    const envelope = readEnvelope();
    const salt = Buffer.from(envelope.salt, "base64");
    const key = deriveKey(password, salt);
    try {
      decryptVault(key, envelope);
    } catch (e) {
      key.fill(0);
      s.unlockAttempts++;
      await sleep(400);
      if (s.unlockAttempts >= UNLOCK_MAX_ATTEMPTS) {
        destroySession(s);
        clearSessionCookie(res);
        return res.status(429).json({ error: "too_many_attempts" });
      }
      return res.status(401).json({ error: "wrong_password" });
    }
    s.key = key;
    s.salt = salt;
    s.unlocked = true;
    s.unlockAttempts = 0;
    setSessionCookie(req, res, s);
    return res.json({ ok: true, created: false });
  } catch (e) {
    return res.status(500).json({ error: "vault_error" });
  }
});

app.post("/auth/lock", (req, res) => {
  noStore(res);
  const s = getSession(req);
  if (s) destroySession(s);
  clearSessionCookie(res);
  return res.json({ ok: true });
});

/* ---------- Vault API (wajib unlocked) ---------- */
app.get("/api/vault", (req, res) => {
  const s = requireUnlocked(req, res);
  if (!s) return;
  try {
    return res.json(loadVault(s));
  } catch (e) {
    return res.status(500).json({ error: "vault_error" });
  }
});

app.put("/api/vault/account", (req, res) => {
  const s = requireUnlocked(req, res);
  if (!s) return;
  const body = req.body || {};
  const id = String(body.id || "");
  if (!id || id.length > 64) return res.status(400).json({ error: "invalid_id" });
  try {
    const vault = loadVault(s);
    /* Tanda hapus permanen: tab lama yang masih memegang daftar
       akun lama tidak boleh membangkitkan akun yang sudah dihapus
       di browser lain. Id akun baru selalu acak, jadi PUT untuk id
       yang sudah ditombstone hampir pasti unggahan basi. Jalur
       bangkitkan yang disengaja harus eksplisit: resurrect=true. */
    if (isTombstoned(vault, id) && body.resurrect !== true) {
      return res.status(410).json({ error: "deleted" });
    }
    if (body.resurrect === true) {
      vault.deleted = vault.deleted.filter((d) => d.id !== id);
    }
    let acct = vault.accounts.find((a) => a.id === id);
    if (!acct) {
      acct = { id, name: "", jar: null, monitor: null, updatedAt: 0 };
      vault.accounts.push(acct);
    }
    if (typeof body.name === "string") acct.name = body.name.slice(0, 200);
    if (typeof body.accent === "string") acct.accent = body.accent.slice(0, 32);
    /* Fase 4: akun bisa milik Muse atau Gmail. Tanpa baris ini
       whitelist di atas membuang field service, dan akun Gmail
       akan kembali terbaca sebagai akun Muse di browser lain. */
    if (body.service === "muse" || body.service === "gmail") acct.service = body.service;
    if (typeof body.jar === "string") acct.jar = body.jar;
    if (body.monitor === null || (body.monitor && typeof body.monitor === "object")) {
      acct.monitor = body.monitor;
    }
    acct.updatedAt = Date.now();
    writeVault(s.key, s.salt, vault);
    return res.json({ ok: true });
  } catch (e) {
    return res.status(500).json({ error: "vault_error" });
  }
});

app.delete("/api/vault/account/:id", (req, res) => {
  const s = requireUnlocked(req, res);
  if (!s) return;
  try {
    const vault = loadVault(s);
    const before = vault.accounts.length;
    vault.accounts = vault.accounts.filter((a) => a.id !== req.params.id);
    addTombstone(vault, req.params.id);
    writeVault(s.key, s.salt, vault);
    return res.json({ ok: true, existed: vault.accounts.length !== before });
  } catch (e) {
    return res.status(500).json({ error: "vault_error" });
  }
});

/* ---------- Fase 5: kompresi statis (zlib bawaan Node) ----------
   Hanya jalur statis yang dikompresi; endpoint auth/vault tidak
   disentuh. Brotli diutamakan, gzip sebagai cadangan. Permintaan
   Range dilewati supaya respons parsial tidak rusak. Badan respons
   ditampung dulu lalu dikompresi sekali jalan: file statis di sini
   kecil (terbesar wasm Scramjet), dan cara ini menghindari
   deadlock backpressure antara pipe express.static dan stream
   zlib. */
const COMPRESSIBLE = /(text\/|javascript|json|wasm|svg|xml|manifest)/;
function isStaticPath(p) {
  return p === "/" || p === "/index.html" || p === "/sw.js" ||
    p.startsWith("/vendor/") || p.startsWith("/assets/") ||
    p.startsWith("/scram/") || p.startsWith("/utils/") ||
    p.startsWith("/controller/") || p.startsWith("/libcurl/");
}
app.use((req, res, next) => {
  if ((req.method !== "GET" && req.method !== "HEAD") || req.headers.range || !isStaticPath(req.path)) return next();
  const ae = String(req.headers["accept-encoding"] || "");
  const enc = /\bbr\b/.test(ae) ? "br" : (/\bgzip\b/.test(ae) ? "gzip" : null);
  if (!enc) return next();
  const origEnd = res.end.bind(res);
  const chunks = [];
  res.write = (chunk, encoding, cb) => {
    if (chunk) chunks.push(Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk, encoding));
    if (typeof encoding === "function") encoding();
    else if (typeof cb === "function") cb();
    return true;
  };
  res.end = (chunk, encoding, cb) => {
    if (typeof chunk === "function") { cb = chunk; chunk = undefined; encoding = undefined; }
    if (typeof encoding === "function") { cb = encoding; encoding = undefined; }
    if (chunk) chunks.push(Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk, encoding));
    const body = Buffer.concat(chunks);
    const ct = String(res.getHeader("Content-Type") || "");
    const canCompress = !res.headersSent && res.statusCode === 200 && body.length > 0 &&
      !res.getHeader("Content-Encoding") && COMPRESSIBLE.test(ct);
    if (!canCompress) return origEnd(body, cb);
    const done = (err, out) => {
      if (err || !out) return origEnd(body, cb);
      res.setHeader("Content-Encoding", enc);
      res.setHeader("Vary", "Accept-Encoding");
      res.removeHeader("Content-Length");
      origEnd(out, cb);
    };
    if (enc === "br") {
      zlib.brotliCompress(body, { params: { [zlib.constants.BROTLI_PARAM_QUALITY]: 5 } }, done);
    } else {
      zlib.gzip(body, done);
    }
  };
  next();
});

/* ---------- Static + Scramjet (tidak diubah) ----------
   Fase 5: aset vendor/assets diberi Cache-Control panjang
   immutable; mount Scramjet seminggu; index.html dan sw.js
   no-cache supaya shell selalu segar. */
const weekCache = (res) => res.setHeader("Cache-Control", "public, max-age=604800");
app.use("/scram/", express.static(scramjetPath, { setHeaders: weekCache }));
app.use("/utils/", express.static(dirOf("@mercuryworkshop/scramjet-utils"), { setHeaders: weekCache }));
app.use("/controller/", express.static(dirOf("@mercuryworkshop/scramjet-controller"), { setHeaders: weekCache }));
app.use("/libcurl/", express.static(dirOf("@mercuryworkshop/libcurl-transport"), { setHeaders: weekCache }));
app.use(express.static(path.join(__dirname, "public"), {
  setHeaders(res, filePath) {
    if (/[\\/]vendor[\\/]|[\\/]assets[\\/]/.test(filePath)) {
      res.setHeader("Cache-Control", "public, max-age=31536000, immutable");
    } else if (/(^|[\\/])(sw\.js|index\.html)$/.test(filePath)) {
      res.setHeader("Cache-Control", "no-cache");
    }
  },
}));

const server = http.createServer(app);

server.on("upgrade", (req, socket, head) => {
  const wispPath = new URL(req.url ?? "/", "http://localhost").pathname;
  if (wispPath === "/wisp/" || wispPath === PREFIX + "/wisp/") {
    const s = getSession(req);
    if (!s || !s.unlocked || !s.key) {
      socket.write("HTTP/1.1 401 Unauthorized\r\nConnection: close\r\n\r\n");
      socket.end();
      return;
    }
    touch(s);
    req.url = "/wisp/";
    wisp.routeRequest(req, socket, head);
    return;
  }
  socket.end();
});

server.listen(8101, "127.0.0.1", () => console.log("muse-x-neura on 127.0.0.1:8101"));

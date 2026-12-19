'use strict';
// Servidor do jogo de diagnóstico CFW-09 / CFW-11 com código de convite.
// Sem dependências externas: só Node.js.
// Armazenamento durável suportado: git-ssh (repositório privado via Deploy Key), github API, postgres ou arquivo local.
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const net = require('net');
const { execFile } = require('child_process');

const NO_RENDER = process.env.RENDER === 'true';
const PORT = Number(process.env.PORT || process.env.PORTA || 8787);
const HOST = process.env.HOST || (NO_RENDER || process.env.PORT ? '0.0.0.0' : '127.0.0.1');
const CONFIAR_PROXY = process.env.TRUST_PROXY === '1' || NO_RENDER;

const BASE = __dirname;
const JOGO = path.join(BASE, 'privado', 'jogo.html');
const JOGO_ENC = path.join(BASE, 'privado', 'jogo.html.enc');
const DADOS_DIR = process.env.PASTA_DADOS || path.join(BASE, 'dados');
const DADOS = path.join(DADOS_DIR, 'convites.json');
// A senha de administrador local fica FORA desta pasta, para não ir junto em zips/repositórios.
const SEGREDOS_DIR = process.env.PASTA_SEGREDOS || path.join(BASE, '..', 'diagnostico-convite-segredos');
const ARQ_SENHA = path.join(SEGREDOS_DIR, 'senha-admin.txt');
const ARQ_CHAVE = path.join(SEGREDOS_DIR, 'chave-dados.key');

const SESSAO_MS = 7 * 24 * 60 * 60 * 1000; // sessão do jogador: 7 dias (604800 s)
const ADMIN_MS = 60 * 60 * 1000;            // sessão do administrador: 1 h
const MAX_ERROS = 5;                        // tentativas erradas antes de bloquear
const JANELA_MS = 15 * 60 * 1000;           // janela de contagem / tempo de bloqueio
const ALFABETO = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789'; // sem 0/O/1/I

// ---------- segredos ----------
const ENV_SENHA = (process.env.SENHA_ADMIN || '').trim();
const ENV_CHAVE = (process.env.CHAVE_DADOS || '').trim();

function garantirSegredosLocais() {
  fs.mkdirSync(SEGREDOS_DIR, { recursive: true, mode: 0o700 });
  fs.chmodSync(SEGREDOS_DIR, 0o700);
  if (!fs.existsSync(ARQ_SENHA)) {
    const senha = crypto.randomBytes(18).toString('base64url');
    fs.writeFileSync(ARQ_SENHA, senha + '\n', { mode: 0o600 });
  }
  fs.chmodSync(ARQ_SENHA, 0o600);
  if (!fs.existsSync(ARQ_CHAVE)) {
    fs.writeFileSync(ARQ_CHAVE, crypto.randomBytes(32).toString('hex') + '\n', { mode: 0o600 });
  }
  fs.chmodSync(ARQ_CHAVE, 0o600);
}

if (NO_RENDER) {
  if (!ENV_SENHA) {
    console.error('ERRO: defina a variável de ambiente SENHA_ADMIN no Render.');
    process.exit(1);
  }
  if (!/^[0-9a-fA-F]{64}$/.test(ENV_CHAVE)) {
    console.error('ERRO: defina a variável de ambiente CHAVE_DADOS (64 caracteres hexadecimais) no Render.');
    process.exit(1);
  }
} else if (!ENV_SENHA || !ENV_CHAVE) {
  garantirSegredosLocais();
}

const senhaAdmin = () => ENV_SENHA || fs.readFileSync(ARQ_SENHA, 'utf8').trim();
const chaveDados = () => {
  const hex = ENV_CHAVE || fs.readFileSync(ARQ_CHAVE, 'utf8').trim();
  const buf = Buffer.from(hex, 'hex');
  if (buf.length !== 32) throw new Error('CHAVE_DADOS inválida (esperado 32 bytes em hex).');
  return buf;
};
const chaveJogo = () => crypto.createHmac('sha256', chaveDados()).update('jogo-html-v1').digest();

// ---------- leitura do jogo (local ou cifrado em repouso) ----------
let JOGO_HTML_CACHE = null;
function carregarJogoHtml() {
  if (fs.existsSync(JOGO)) {
    return fs.readFileSync(JOGO, 'utf8');
  }
  if (JOGO_HTML_CACHE) return JOGO_HTML_CACHE;
  if (!fs.existsSync(JOGO_ENC)) {
    throw new Error('Arquivo do jogo ausente (nem jogo.html nem jogo.html.enc encontrado).');
  }
  const b = fs.readFileSync(JOGO_ENC);
  const d = crypto.createDecipheriv('aes-256-gcm', chaveJogo(), b.subarray(0, 12));
  d.setAuthTag(b.subarray(12, 28));
  JOGO_HTML_CACHE = Buffer.concat([d.update(b.subarray(28)), d.final()]).toString('utf8');
  return JOGO_HTML_CACHE;
}

// ---------- armazenamento durável ----------
const STORE_GIT_URL = (process.env.STORE_GIT_URL || '').trim();
const STORE_SSH_KEY_B64 = (process.env.STORE_SSH_KEY_B64 || '').trim();
const STORE_GIT_FILE = (process.env.STORE_GIT_FILE || 'convites.json').trim();
const DATABASE_URL = (process.env.DATABASE_URL || '').trim();
const GITHUB_TOKEN = (process.env.GITHUB_TOKEN || '').trim();
const GITHUB_REPO = (process.env.GITHUB_REPO || '').trim();
const GITHUB_BRANCH = (process.env.GITHUB_BRANCH || 'main').trim();
const GITHUB_DATA_PATH = (process.env.GITHUB_DATA_PATH || 'dados/convites.json').trim().replace(/^\/+/, '');
const GITHUB_API_BASE = (process.env.GITHUB_API_BASE || 'https://api.github.com').trim().replace(/\/+$/, '');

const TIPO_STORE = (STORE_GIT_URL && STORE_SSH_KEY_B64)
  ? 'git-ssh'
  : (DATABASE_URL ? 'postgres' : (GITHUB_TOKEN && GITHUB_REPO ? 'github' : 'arquivo'));

if (NO_RENDER && TIPO_STORE === 'arquivo' && process.env.PERMITIR_ARQUIVO_LOCAL !== '1') {
  console.error('ERRO: o sistema de arquivos do Render Free é efêmero. Configure armazenamento durável (STORE_GIT_URL+STORE_SSH_KEY_B64, DATABASE_URL ou GITHUB_TOKEN+GITHUB_REPO).');
  process.exit(1);
}

let db = { convites: [], sessoes: {} };
let pgPool = null;
let ghSha = null;
let gitWorkDir = null;
let gitEnv = null;
let filaSalvar = Promise.resolve();

function normalizarDb(obj) {
  return {
    convites: Array.isArray(obj && obj.convites) ? obj.convites : [],
    sessoes: obj && obj.sessoes && typeof obj.sessoes === 'object' ? obj.sessoes : {},
  };
}

function rodarGit(args, cwd) {
  return new Promise((resolve, reject) => {
    execFile('git', args, { cwd, env: gitEnv, timeout: 30000 }, (err, stdout, stderr) => {
      if (err) {
        const e = new Error('git ' + args[0] + ' falhou: ' + (stderr || err.message).trim());
        e.code = err.code;
        return reject(e);
      }
      resolve({ stdout, stderr });
    });
  });
}

async function gitInicializar() {
  const baseTmp = process.env.STORE_TMP_DIR || '/tmp/diag-store-' + process.pid;
  fs.rmSync(baseTmp, { recursive: true, force: true });
  fs.mkdirSync(baseTmp, { recursive: true, mode: 0o700 });
  const keyPath = path.join(baseTmp, 'key');
  const khPath = path.join(baseTmp, 'known_hosts');
  const repoDir = path.join(baseTmp, 'repo');
  const keyRaw = Buffer.from(STORE_SSH_KEY_B64, 'base64').toString('utf8');
  fs.writeFileSync(keyPath, keyRaw.endsWith('\n') ? keyRaw : keyRaw + '\n', { mode: 0o600 });
  fs.chmodSync(keyPath, 0o600);
  // Chave oficial ed25519 do github.com (pinned para evitar MITM)
  fs.writeFileSync(
    khPath,
    'github.com ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIOMqqnkVzrm0SdG6UOoqKLsabgH5C9okWi0dh2l9GKJl\n',
    { mode: 0o600 }
  );
  gitEnv = Object.assign({}, process.env, {
    GIT_SSH_COMMAND: 'ssh -i ' + keyPath + ' -o IdentitiesOnly=yes -o StrictHostKeyChecking=yes -o UserKnownHostsFile=' + khPath + ' -o BatchMode=yes',
    GIT_TERMINAL_PROMPT: '0',
  });
  await rodarGit(['clone', '--depth', '1', STORE_GIT_URL, repoDir], baseTmp);
  await rodarGit(['config', 'user.name', 'diagnostico-store'], repoDir);
  await rodarGit(['config', 'user.email', 'store@local'], repoDir);
  gitWorkDir = repoDir;
  const arq = path.join(gitWorkDir, STORE_GIT_FILE);
  if (fs.existsSync(arq)) {
    return normalizarDb(JSON.parse(fs.readFileSync(arq, 'utf8')));
  }
  return normalizarDb({});
}

async function gitGravar(payload) {
  const arq = path.join(gitWorkDir, STORE_GIT_FILE);
  const txt = JSON.stringify(payload, null, 2) + '\n';
  for (let tentativa = 0; tentativa < 3; tentativa++) {
    fs.mkdirSync(path.dirname(arq), { recursive: true });
    fs.writeFileSync(arq, txt, { mode: 0o600 });
    await rodarGit(['add', STORE_GIT_FILE], gitWorkDir);
    let mudou = true;
    try {
      await rodarGit(['diff', '--cached', '--quiet'], gitWorkDir);
      mudou = false;
    } catch {
      mudou = true;
    }
    if (!mudou) return;
    await rodarGit(['commit', '-m', 'Atualizar estado cifrado de convites'], gitWorkDir);
    try {
      await rodarGit(['push', 'origin', 'HEAD'], gitWorkDir);
      return;
    } catch (e) {
      if (tentativa === 2) throw e;
      await rodarGit(['fetch', '--depth', '1', 'origin'], gitWorkDir);
      await rodarGit(['reset', '--hard', 'FETCH_HEAD'], gitWorkDir);
    }
  }
}

function ghHeaders() {
  return {
    Authorization: 'Bearer ' + GITHUB_TOKEN,
    Accept: 'application/vnd.github+json',
    'User-Agent': 'diagnostico-drives',
    'X-GitHub-Api-Version': '2022-11-28',
  };
}
function ghUrl() {
  const pathEnc = GITHUB_DATA_PATH.split('/').map(encodeURIComponent).join('/');
  return GITHUB_API_BASE + '/repos/' + GITHUB_REPO + '/contents/' + pathEnc;
}
async function ghLer() {
  const r = await fetch(ghUrl() + '?ref=' + encodeURIComponent(GITHUB_BRANCH), { headers: ghHeaders() });
  if (r.status === 404) { ghSha = null; return normalizarDb({}); }
  if (!r.ok) throw new Error('GitHub leitura falhou: HTTP ' + r.status);
  const j = await r.json();
  ghSha = j.sha || null;
  const txt = Buffer.from(String(j.content || '').replace(/\s+/g, ''), 'base64').toString('utf8');
  return normalizarDb(JSON.parse(txt));
}
async function ghGravar(payload) {
  const content = Buffer.from(JSON.stringify(payload, null, 2), 'utf8').toString('base64');
  for (let tentativa = 0; tentativa < 3; tentativa++) {
    const body = { message: 'Atualizar estado cifrado de convites', content, branch: GITHUB_BRANCH };
    if (ghSha) body.sha = ghSha;
    const r = await fetch(ghUrl(), {
      method: 'PUT',
      headers: Object.assign({ 'Content-Type': 'application/json' }, ghHeaders()),
      body: JSON.stringify(body),
    });
    if (r.ok) { const j = await r.json(); ghSha = (j.content && j.content.sha) || ghSha; return; }
    if (r.status === 409 || r.status === 422) {
      const cur = await fetch(ghUrl() + '?ref=' + encodeURIComponent(GITHUB_BRANCH), { headers: ghHeaders() });
      if (cur.ok) { const cj = await cur.json(); ghSha = cj.sha || null; }
      continue;
    }
    throw new Error('GitHub gravação falhou: HTTP ' + r.status);
  }
  throw new Error('GitHub gravação falhou após conflitos repetidos');
}

async function carregar() {
  // Valida que o jogo (local ou cifrado) abre corretamente na inicialização
  carregarJogoHtml();
  if (TIPO_STORE === 'git-ssh') {
    db = await gitInicializar();
    return;
  }
  if (TIPO_STORE === 'postgres') {
    const { Pool } = require('pg');
    const localDb = /@(localhost|127\.0\.0\.1)([:/]|$)/.test(DATABASE_URL);
    pgPool = new Pool({ connectionString: DATABASE_URL, ssl: localDb ? false : { rejectUnauthorized: false } });
    await pgPool.query(
      'CREATE TABLE IF NOT EXISTS convites_estado (id TEXT PRIMARY KEY, dados JSONB NOT NULL, atualizado_em TIMESTAMPTZ NOT NULL DEFAULT NOW())'
    );
    const r = await pgPool.query('SELECT dados FROM convites_estado WHERE id = $1', ['principal']);
    db = r.rows.length ? normalizarDb(r.rows[0].dados) : normalizarDb({});
    return;
  }
  if (TIPO_STORE === 'github') {
    db = await ghLer();
    return;
  }
  fs.mkdirSync(DADOS_DIR, { recursive: true, mode: 0o700 });
  if (fs.existsSync(DADOS)) {
    try { db = normalizarDb(JSON.parse(fs.readFileSync(DADOS, 'utf8'))); }
    catch (e) { console.error('Arquivo de dados ilegível:', e.message); process.exit(1); }
  } else {
    db = normalizarDb({});
  }
}

function salvar() {
  const snapshot = JSON.parse(JSON.stringify(db));
  filaSalvar = filaSalvar.then(async () => {
    if (TIPO_STORE === 'git-ssh') {
      await gitGravar(snapshot);
      return;
    }
    if (TIPO_STORE === 'postgres') {
      await pgPool.query(
        'INSERT INTO convites_estado (id, dados, atualizado_em) VALUES ($1, $2::jsonb, NOW()) ON CONFLICT (id) DO UPDATE SET dados = EXCLUDED.dados, atualizado_em = NOW()',
        ['principal', JSON.stringify(snapshot)]
      );
      return;
    }
    if (TIPO_STORE === 'github') {
      await ghGravar(snapshot);
      return;
    }
    fs.mkdirSync(DADOS_DIR, { recursive: true, mode: 0o700 });
    const tmp = DADOS + '.tmp';
    fs.writeFileSync(tmp, JSON.stringify(snapshot, null, 2), { mode: 0o600 });
    fs.renameSync(tmp, DADOS);
  });
  return filaSalvar;
}

// ---------- utilidades ----------
const sha = (s) => crypto.createHash('sha256').update(s).digest('hex');
const hmac = (s) => crypto.createHmac('sha256', chaveDados()).update(s).digest('hex');
const igual = (a, b) => { const x = Buffer.from(sha(a)), y = Buffer.from(sha(b)); return crypto.timingSafeEqual(x, y); };
const esc = (s) => String(s == null ? '' : s).replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const normalizar = (c) => String(c || '').toUpperCase().replace(/[^A-Z0-9]/g, '');
const formatar = (c) => c.replace(/(.{4})(?=.)/g, '$1-');
const quando = (t) => t ? new Date(t).toLocaleString('pt-BR', { timeZone: 'America/Sao_Paulo', day: '2-digit', month: '2-digit', year: 'numeric', hour: '2-digit', minute: '2-digit' }) : '—';

function cifrar(texto) {
  const iv = crypto.randomBytes(12);
  const c = crypto.createCipheriv('aes-256-gcm', chaveDados(), iv);
  const ct = Buffer.concat([c.update(texto, 'utf8'), c.final()]);
  return Buffer.concat([iv, c.getAuthTag(), ct]).toString('base64');
}
function decifrar(b64) {
  try {
    const b = Buffer.from(b64, 'base64');
    const d = crypto.createDecipheriv('aes-256-gcm', chaveDados(), b.subarray(0, 12));
    d.setAuthTag(b.subarray(12, 28));
    return Buffer.concat([d.update(b.subarray(28)), d.final()]).toString('utf8');
  } catch (e) { return '(não foi possível ler: chave ausente)'; }
}

function novoCodigo() {
  let s = '';
  while (s.length < 16) { const b = crypto.randomBytes(1)[0]; if (b < 256 - (256 % 32)) s += ALFABETO[b % 32]; }
  return s;
}

function cookies(req) {
  const out = {};
  String(req.headers.cookie || '').split(';').forEach((p) => {
    const i = p.indexOf('='); if (i > 0) out[p.slice(0, i).trim()] = decodeURIComponent(p.slice(i + 1).trim());
  });
  return out;
}
function lerCorpo(req) {
  return new Promise((resolve) => {
    let buf = '';
    req.on('data', (d) => { buf += d; if (buf.length > 10000) req.destroy(); });
    req.on('end', () => { const o = {}; new URLSearchParams(buf).forEach((v, k) => { o[k] = v; }); resolve(o); });
  });
}

// ---------- proxy seguro e IP real do cliente ----------
function normalizarIp(raw) {
  if (!raw) return '';
  let s = String(raw).trim();
  if (s.startsWith('::ffff:')) s = s.slice(7);
  return net.isIP(s) ? s : '';
}

function ipPrivado(raw) {
  const s = normalizarIp(raw);
  if (!s) return false;
  if (net.isIPv4(s)) {
    const [a, b] = s.split('.').map(Number);
    if (a === 127 || a === 10 || a === 0) return true;
    if (a === 172 && b >= 16 && b <= 31) return true;
    if (a === 192 && b === 168) return true;
    if (a === 100 && b >= 64 && b <= 127) return true;
    if (a === 169 && b === 254) return true;
    return false;
  }
  const low = s.toLowerCase();
  return low === '::1' || low === '::' || low.startsWith('fc') || low.startsWith('fd') || /^fe[89ab]/.test(low);
}

function confiarProxy(req) {
  return CONFIAR_PROXY && ipPrivado(req.socket && req.socket.remoteAddress);
}

function ip(req) {
  const direto = normalizarIp(req.socket && req.socket.remoteAddress) || '?';
  if (!confiarProxy(req)) return direto;
  for (const h of ['true-client-ip', 'cf-connecting-ip']) {
    const cand = normalizarIp(req.headers[h]);
    if (cand) return cand;
  }
  const xff = String(req.headers['x-forwarded-for'] || '');
  if (xff) {
    const partes = xff.split(',').map((x) => normalizarIp(x)).filter(Boolean);
    for (let i = partes.length - 1; i >= 0; i--) {
      if (!ipPrivado(partes[i])) return partes[i];
    }
    if (partes.length) return partes[partes.length - 1];
  }
  return direto;
}

function ehHttps(req) {
  if (process.env.FORCAR_COOKIE_SEGURO === '1') return true;
  if (req.socket && req.socket.encrypted) return true;
  if (confiarProxy(req)) {
    const proto = String(req.headers['x-forwarded-proto'] || '').split(',')[0].trim().toLowerCase();
    if (proto === 'https') return true;
  }
  return false;
}

// ---------- limite de tentativas ----------
const erros = new Map();
function bloqueado(chave) {
  const e = erros.get(chave);
  if (!e) return 0;
  if (e.bloqueadoAte && e.bloqueadoAte > Date.now()) return Math.ceil((e.bloqueadoAte - Date.now()) / 60000);
  if (e.bloqueadoAte || Date.now() - e.desde > JANELA_MS) erros.delete(chave);
  return 0;
}
function registrarErro(chave) {
  let e = erros.get(chave);
  if (!e || Date.now() - e.desde > JANELA_MS) e = { n: 0, desde: Date.now(), bloqueadoAte: 0 };
  e.n++;
  if (e.n >= MAX_ERROS) e.bloqueadoAte = Date.now() + JANELA_MS;
  erros.set(chave, e);
}
const limparErros = (chave) => erros.delete(chave);

// ---------- sessões ----------
async function sessaoJogador(req) {
  const tok = cookies(req).convite_sessao;
  if (!tok) return null;
  const s = db.sessoes[sha(tok)];
  if (!s) return null;
  if (Date.now() - s.criada > SESSAO_MS) { delete db.sessoes[sha(tok)]; await salvar(); return null; }
  const c = db.convites.find((x) => x.id === s.convite);
  if (!c || c.revogado) { delete db.sessoes[sha(tok)]; await salvar(); return null; }
  return { sessao: s, convite: c };
}
const admins = new Map();
function sessaoAdmin(req) {
  const tok = cookies(req).admin_sessao;
  if (!tok) return null;
  const a = admins.get(sha(tok));
  if (!a) return null;
  if (Date.now() - a.criada > ADMIN_MS) { admins.delete(sha(tok)); return null; }
  return a;
}
const cookie = (req, nome, valor, maxAge) =>
  nome + '=' + valor + '; Path=/; HttpOnly; SameSite=Strict' +
  (ehHttps(req) ? '; Secure' : '') +
  (maxAge != null ? '; Max-Age=' + maxAge : '');

// ---------- páginas ----------
const CSS = ":root{color-scheme:dark;--ink:#f5f5f7;--mut:#9a9aa3;--dim:#63636b;--line:rgba(255,255,255,.09);--line2:rgba(255,255,255,.16);--acc:#8f7cff;--acc2:#b8adff;--win:#5fe39a;--lose:#ff6f6f;--ease:cubic-bezier(.2,.8,.2,1)}\n*{box-sizing:border-box;-webkit-tap-highlight-color:transparent}\nhtml{background:#050507}\nbody{margin:0;min-height:100vh;min-height:100dvh;color:var(--ink);font:16px/1.5 Inter,system-ui,-apple-system,\"Segoe UI\",Roboto,sans-serif;background:\n radial-gradient(95% 50% at 50% -8%,rgba(143,124,255,.28) 0%,rgba(143,124,255,.07) 42%,transparent 72%),\n radial-gradient(70% 40% at 110% 45%,rgba(70,120,255,.09),transparent 70%),\n linear-gradient(180deg,#0d0d12 0%,#070709 45%,#050507 100%) fixed;background-color:#050507}\n.wrap{max-width:560px;margin:0 auto;padding:12px 16px}\n.ic{width:20px;height:20px;flex:0 0 auto;vertical-align:middle}\nheader.top{position:sticky;top:0;z-index:5;background:rgba(8,8,11,.72);border-bottom:1px solid var(--line);-webkit-backdrop-filter:blur(18px) saturate(1.3);backdrop-filter:blur(18px) saturate(1.3)}\n.top .wrap{display:flex;align-items:center;gap:10px;padding-top:10px;padding-bottom:10px}\n.appicon{flex:0 0 40px;width:40px;height:40px;border-radius:12px;display:grid;place-items:center;color:#fff;background:linear-gradient(145deg,#a594ff,#6a55f0 55%,#3d2fb0);box-shadow:0 6px 18px rgba(111,92,255,.38),inset 0 1px 0 rgba(255,255,255,.35)}\n.appicon .ic{width:22px;height:22px}\n.brand{font-weight:700;font-size:15px;line-height:1.2;flex:1;min-width:0}.brand .bt{display:block;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}\n.brand small{display:block;font-weight:500;color:var(--mut);font-size:11.5px;margin-top:2px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}\n.card{position:relative;background:linear-gradient(180deg,rgba(255,255,255,.07),rgba(255,255,255,.03));border:1px solid var(--line);border-radius:24px;padding:20px 18px;margin:16px 0;box-shadow:0 14px 36px rgba(0,0,0,.45),inset 0 1px 0 rgba(255,255,255,.06);animation:entra .42s var(--ease) both}\n.card+.card{animation-delay:.07s}\nh1{font-size:27px;line-height:1.15;margin:4px 0 8px;letter-spacing:-.6px;font-weight:800}h2{font-size:18px;margin:0 0 8px;font-weight:700;letter-spacing:-.2px}\nh3{font-size:11.5px;margin:14px 0 6px;color:var(--mut);text-transform:uppercase;letter-spacing:1px}p{margin:6px 0}.mut{color:var(--mut)}.small{font-size:13px}\nlabel{display:block;font-size:13px;color:var(--mut);margin:14px 0 6px;font-weight:600}\ninput[type=text],input[type=password]{width:100%;font:inherit;font-size:20px;color:var(--ink);background:rgba(0,0,0,.38);border:1px solid var(--line2);border-radius:16px;padding:14px;min-height:56px;outline:none;transition:border-color .2s,box-shadow .2s}\ninput:focus{border-color:var(--acc);box-shadow:0 0 0 4px rgba(143,124,255,.22)}\ninput.cod{font-family:\"Courier New\",ui-monospace,monospace;letter-spacing:2px;text-transform:uppercase;text-align:center;font-weight:700}\ninput.cod::placeholder{color:#4d4d57;font-weight:500}\nbutton{font:inherit;cursor:pointer;border-radius:16px;border:1px solid var(--line);background:rgba(255,255,255,.06);color:var(--ink);padding:12px 14px;min-height:48px;transition:transform .14s var(--ease),filter .18s,background .18s}\nbutton:active{transform:scale(.965)}\nbutton:focus-visible{outline:2px solid var(--acc2);outline-offset:2px}\n.btn-main{background:linear-gradient(180deg,#fff,#e9e7ff);color:#0b0a12;border-color:transparent;font-weight:800;width:100%;font-size:17px;min-height:56px;margin-top:14px;border-radius:18px;box-shadow:0 10px 26px rgba(143,124,255,.28),inset 0 1px 0 #fff}\n.btn-peq{min-height:38px;padding:6px 12px;border-radius:12px;font-size:13px;font-weight:700;display:inline-flex;align-items:center;gap:6px}\n.btn-rev{border-color:rgba(255,111,111,.5);color:#ff9a9a;background:rgba(255,111,111,.08)}\n.btn-ghost{font-weight:600;background:rgba(255,255,255,.06)}\n.btn-sair{display:grid;place-items:center;width:40px;height:40px;min-height:40px;padding:0;border-radius:12px;color:var(--mut)}\n.aviso{display:flex;gap:8px;align-items:flex-start;border-radius:14px;padding:11px 12px;margin:12px 0;font-size:14px;font-weight:600;animation:treme .4s ease both}\n.aviso .ic{margin-top:1px}\n.aviso.bad{border:1px solid rgba(255,111,111,.55);background:rgba(255,111,111,.10);color:#ffb3b3}\n.aviso.good{border:1px solid rgba(95,227,154,.5);background:rgba(95,227,154,.08);color:var(--win);animation:entra .35s var(--ease) both}\n.hero-ic{width:72px;height:72px;border-radius:22px;margin:4px auto 16px;display:grid;place-items:center;color:#fff;background:linear-gradient(145deg,#a594ff,#6a55f0 55%,#3d2fb0);box-shadow:0 12px 30px rgba(111,92,255,.45),inset 0 1px 0 rgba(255,255,255,.35);animation:pop .55s var(--ease) .1s both}\n.hero-ic .ic{width:36px;height:36px}\n.hero-ic.admin{background:linear-gradient(145deg,#4b4b58,#2a2a33 60%,#1b1b22);box-shadow:0 12px 30px rgba(0,0,0,.5),inset 0 1px 0 rgba(255,255,255,.18)}\n.centro{text-align:center}\n.badge-restrito{display:inline-flex;align-items:center;gap:6px;border-radius:999px;padding:4px 11px;font-size:12px;font-weight:700;color:var(--acc2);background:rgba(143,124,255,.14);border:1px solid rgba(143,124,255,.28);margin-bottom:10px}\n.badge-restrito .ic{width:14px;height:14px}\n.novo-card{border-color:rgba(95,227,154,.35);background:linear-gradient(160deg,rgba(95,227,154,.12),rgba(255,255,255,.03) 60%)}\n.novo{font-family:\"Courier New\",ui-monospace,monospace;font-size:25px;font-weight:700;letter-spacing:2px;color:#9dffc0;background:linear-gradient(180deg,#050506,#101014);border:1px solid rgba(255,255,255,.14);border-radius:14px;padding:12px;margin:10px 0;text-align:center;user-select:all;white-space:nowrap;box-shadow:inset 0 3px 10px rgba(0,0,0,.9),0 0 22px rgba(95,227,154,.12);text-shadow:0 0 12px rgba(125,255,168,.5);animation:pop .45s var(--ease) both}\n.resumo{display:flex;gap:8px;margin:4px 0 12px}\n.resumo div{flex:1;border-radius:14px;padding:8px 10px;text-align:center;background:rgba(0,0,0,.28);border:1px solid var(--line);font-size:12px;color:var(--mut)}\n.resumo b{display:block;font-size:20px;color:var(--ink);font-weight:800}\n.convites{display:grid;gap:10px}\n.convite{border-radius:18px;padding:12px 14px;background:rgba(255,255,255,.045);border:1px solid var(--line);animation:entra .35s var(--ease) both}\n.convite.rev{opacity:.62}\n.convite .l1{display:flex;align-items:center;justify-content:space-between;gap:8px}\n.convite .quem{font-weight:700;min-width:0;overflow:hidden;text-overflow:ellipsis}\n.convite .cod-lista{font-family:\"Courier New\",ui-monospace,monospace;font-weight:700;letter-spacing:1.5px;font-size:18px;margin:6px 0 2px;user-select:all}\n.convite .l3{display:flex;align-items:flex-end;justify-content:space-between;gap:8px;margin-top:4px}\n.tag{display:inline-flex;align-items:center;gap:5px;border-radius:999px;padding:3px 10px;font-size:12px;font-weight:700;white-space:nowrap}\n.tag:before{content:\"\";width:7px;height:7px;border-radius:50%;background:currentColor}\n.tag.on{background:rgba(95,227,154,.14);color:var(--win)}.tag.off{background:rgba(255,111,111,.14);color:var(--lose)}\n.rodape{color:var(--dim);font-size:12px;text-align:center;margin:22px 0 10px}form.inline{display:inline}\n@keyframes entra{from{opacity:0;transform:translateY(14px)}to{opacity:1;transform:none}}\n@keyframes pop{0%{transform:scale(.5);opacity:0}60%{transform:scale(1.08);opacity:1}100%{transform:scale(1)}}\n@keyframes treme{0%{opacity:0;transform:translateY(-6px)}30%{opacity:1;transform:translateX(-6px)}55%{transform:translateX(5px)}75%{transform:translateX(-3px)}100%{transform:none}}\n@media (prefers-reduced-motion:reduce){*,*:before,*:after{animation-duration:.001ms!important;animation-delay:0ms!important;transition-duration:.001ms!important}button:active{transform:none}}";

const ICONES = {
  gauge: '<rect x="7" y="7" width="10" height="10" rx="2"/><rect x="10" y="10" width="4" height="4" rx=".8"/><path d="M9.5 3.5v3.5M14.5 3.5v3.5M9.5 17v3.5M14.5 17v3.5M3.5 9.5h3.5M3.5 14.5h3.5M17 9.5h3.5M17 14.5h3.5"/>',
  lock: '<rect x="5" y="10.5" width="14" height="10" rx="2.5"/><path d="M8 10.5V7.5a4 4 0 0 1 8 0v3"/><circle cx="12" cy="15.5" r="1.2" fill="currentColor"/>',
  shield: '<path d="M12 3l7 3v5c0 4.5-3 8.3-7 10-4-1.7-7-5.5-7-10V6z"/><path d="M9 12l2 2 4-4"/>',
  alerta: '<circle cx="12" cy="12" r="9"/><path d="M12 7.5v5M12 16.2v.1"/>',
  ok: '<circle cx="12" cy="12" r="9"/><path d="M8 12.5l2.7 2.7L16 9.8"/>',
  sair: '<path d="M10 4H6a2 2 0 0 0-2 2v12a2 2 0 0 0 2 2h4"/><path d="M15 8l4 4-4 4M19 12H9"/>',
  mais: '<path d="M12 5v14M5 12h14"/>'
};
const ico = (n) => '<svg class="ic" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">' + ICONES[n] + '</svg>';
const aviso = (msg, tipo) => msg ? '<div class="aviso ' + tipo + '">' + ico(tipo === 'good' ? 'ok' : 'alerta') + '<span>' + esc(msg) + '</span></div>' : '';

function pagina(titulo, sub, corpo, extra, icone) {
  return '<!DOCTYPE html><html lang="pt-BR"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover"><meta name="theme-color" content="#0b0b10"><meta name="robots" content="noindex,nofollow">' +
    '<title>' + esc(titulo) + '</title><style>' + CSS + '</style></head><body>' +
    '<header class="top"><div class="wrap"><div class="appicon" aria-hidden="true">' + ico(icone || 'gauge') + '</div><div class="brand"><span class="bt">' + esc(titulo) + '</span><small>' + esc(sub) + '</small></div>' + (extra || '') + '</div></header>' +
    '<main class="wrap">' + corpo + '<p class="rodape">Acesso restrito · somente com convite</p></main></body></html>';
}

function telaConvite(msg, status) {
  return pagina('Diagnóstico CFW-09 e CFW-11', 'Jogo de diagnóstico · acesso por convite',
    '<div class="card centro"><div class="hero-ic">' + ico('lock') + '</div><div class="badge-restrito">' + ico('lock') + 'Acesso por convite</div>' +
    '<h1>Digite seu código de convite</h1>' +
    '<p class="mut">Este jogo é restrito. Use o código de convite que você recebeu. Não é preciso criar conta.</p>' +
    aviso(msg, 'bad') +
    '<form method="post" action="/entrar" autocomplete="off" style="text-align:left"><label for="codigo">Código de convite</label>' +
    '<input class="cod" id="codigo" name="codigo" type="text" placeholder="XXXX-XXXX-XXXX-XXXX" maxlength="40" autocapitalize="characters" spellcheck="false" required autofocus>' +
    '<button class="btn-main" type="submit">Entrar</button></form></div>');
}

function telaAdminLogin(msg) {
  return pagina('Administração', 'Diagnóstico CFW-09 e CFW-11 · administração',
    '<div class="card centro"><div class="hero-ic admin">' + ico('shield') + '</div><h1>Área do administrador</h1><p class="mut">Entre com a senha de administrador. Os códigos de convite dos jogadores não abrem esta área.</p>' +
    aviso(msg, 'bad') +
    '<form method="post" action="/admin/entrar" autocomplete="off" style="text-align:left"><label for="senha">Senha de administrador</label>' +
    '<input id="senha" name="senha" type="password" required autofocus><button class="btn-main" type="submit">Entrar</button></form></div>', '', 'shield');
}

function telaAdmin(a, opts) {
  opts = opts || {};
  const linhas = db.convites.slice().reverse().map((c, i) => {
    const ativas = Object.values(db.sessoes).filter((s) => s.convite === c.id && Date.now() - s.criada <= SESSAO_MS).length;
    return '<div class="convite' + (c.revogado ? ' rev' : '') + '" style="animation-delay:' + Math.min(i, 8) * 40 + 'ms"><div class="l1"><div class="quem">' + esc(c.nome || 'Sem nome') + '</div>' +
      (c.revogado ? '<span class="tag off">Revogado</span>' : '<span class="tag on">Ativo</span>') + '</div>' +
      '<div class="cod-lista">' + esc(formatar(decifrar(c.codigo_cifrado))) + '</div>' +
      '<div class="l3"><div class="mut small">Criado em ' + esc(quando(c.criado)) + (c.ultimo_uso ? ' · último uso ' + esc(quando(c.ultimo_uso)) : '') + ' · entradas: ' + (c.usos || 0) +
      (c.revogado ? '<br>Revogado em ' + esc(quando(c.revogado_em)) : '<br>' + ativas + ' sessão(ões) aberta(s)') + '</div>' +
      (c.revogado ? '' : '<form class="inline" method="post" action="/admin/revogar" onsubmit="return confirm(\'Revogar este código? Quem entrou com ele perde o acesso.\')">' +
        '<input type="hidden" name="csrf" value="' + esc(a.csrf) + '"><input type="hidden" name="id" value="' + esc(c.id) + '">' +
        '<button class="btn-peq btn-rev" type="submit">Revogar</button></form>') + '</div></div>';
  }).join('');
  const ativos = db.convites.filter((c) => !c.revogado).length;
  return pagina('Administração', 'Diagnóstico CFW-09 e CFW-11 · administração',
    (opts.novo ? '<div class="card novo-card centro"><h2>Código novo gerado' + (opts.novoNome ? ' para ' + esc(opts.novoNome) : '') + '</h2><div class="novo">' + esc(formatar(opts.novo)) + '</div>' +
      '<p class="mut small">Envie este código para a pessoa. Ele também fica na lista abaixo.</p></div>' : '') +
    aviso(opts.msg, 'good') +
    '<div class="card"><h2>Gerar código de convite</h2><form method="post" action="/admin/gerar">' +
    '<input type="hidden" name="csrf" value="' + esc(a.csrf) + '"><label for="nome">Para quem é? (opcional, só para você lembrar)</label>' +
    '<input id="nome" name="nome" type="text" maxlength="60" placeholder="Ex.: João, técnico">' +
    '<button class="btn-main" type="submit">Gerar código</button></form></div>' +
    '<div class="card"><h2>Códigos (' + ativos + ' ativo(s) de ' + db.convites.length + ')</h2>' +
    '<div class="resumo"><div><b>' + ativos + '</b>ativos</div><div><b>' + (db.convites.length - ativos) + '</b>revogados</div><div><b>' + db.convites.length + '</b>no total</div></div>' +
    (linhas ? '<div class="convites">' + linhas + '</div>' : '<p class="mut">Nenhum código gerado ainda.</p>') +
    '<p class="mut small" style="margin-top:10px">Revogar corta o acesso na hora, inclusive de quem já está com o jogo aberto.</p></div>',
    '<form method="post" action="/admin/sair" style="margin:0"><input type="hidden" name="csrf" value="' + esc(a.csrf) + '"><button class="btn-peq btn-ghost" type="submit">' + ico('sair') + 'Sair</button></form>', 'shield');
}

// Jogo servido: acrescenta um botão "Sair" e uma checagem periódica da sessão,
// para que uma aba já aberta volte à tela de convite quando o código for revogado.
function jogoParaServir() {
  let html = carregarJogoHtml();
  const extra = '<form method="post" action="/sair" class="sair-top" id="sair-top">' +
    '<button type="submit" aria-label="Sair" title="Sair"><svg class="ic" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M10 4H6a2 2 0 0 0-2 2v12a2 2 0 0 0 2 2h4"/><path d="M15 8l4 4-4 4M19 12H9"/></svg></button></form>' +
    '<script>(function(){var f=document.getElementById("sair-top"),w=document.querySelector("header.top .wrap");if(f&&w)w.appendChild(f);})();<' + '/script>' +
    '<script>(function(){function v(){fetch("/sessao",{cache:"no-store"}).then(function(r){if(r.status===401)location.replace("/")}).catch(function(){})}' +
    'setInterval(v,5000);document.addEventListener("visibilitychange",function(){if(!document.hidden)v()});window.addEventListener("pageshow",v)})();<\/script>';
  return html.replace('</body>', extra + '</body>');
}

// ---------- respostas ----------
const SEG = {
  'Cache-Control': 'no-store, no-cache, must-revalidate, private',
  'Pragma': 'no-cache',
  'X-Content-Type-Options': 'nosniff',
  'Referrer-Policy': 'no-referrer',
  'X-Frame-Options': 'DENY',
  'X-Robots-Tag': 'noindex, nofollow',
};
function cabSeg(req, cab) {
  const out = Object.assign({}, SEG, cab || {});
  if (ehHttps(req)) out['Strict-Transport-Security'] = 'max-age=31536000; includeSubDomains';
  return out;
}
function enviar(req, res, status, corpo, tipo, cab) {
  res.writeHead(status, Object.assign({ 'Content-Type': tipo || 'text/html; charset=utf-8' }, cabSeg(req, cab)));
  res.end(corpo);
}
const redirecionar = (req, res, para, cab) => {
  res.writeHead(303, Object.assign({ Location: para }, cabSeg(req, cab)));
  res.end();
};
function querHtml(req) {
  const a = String(req.headers.accept || '');
  return req.method === 'GET' && (a.includes('text/html') || a === '' || a.includes('*/*')) && !/\.(js|css|png|jpe?g|gif|webp|svg|json|map|ico)$/i.test(req.url.split('?')[0]);
}
function negar(req, res, msg) {
  if (querHtml(req)) return enviar(req, res, 401, telaConvite(msg));
  return enviar(req, res, 401, JSON.stringify({ erro: 'Convite necessário' }), 'application/json; charset=utf-8');
}

const servidor = http.createServer(async (req, res) => {
  try {
    const url = new URL(req.url, 'http://localhost');
    const p = url.pathname.replace(/\/+$/, '') || '/';
    const m = req.method;

    // ---- saúde ----
    if (p === '/health' && (m === 'GET' || m === 'HEAD')) {
      return enviar(req, res, 200, m === 'HEAD' ? '' : JSON.stringify({ ok: true }), 'application/json; charset=utf-8');
    }

    // ---- jogador ----
    if (p === '/entrar' && m === 'POST') {
      const chave = 'convite:' + ip(req);
      const min = bloqueado(chave);
      if (min) return enviar(req, res, 429, telaConvite('Muitas tentativas erradas. Tente de novo em ' + min + ' minuto(s).'));
      const corpo = await lerCorpo(req);
      const cod = normalizar(corpo.codigo);
      const h = hmac('convite:' + cod);
      const c = cod.length === 16 ? db.convites.find((x) => igual(x.hash, h)) : null;
      if (!c || c.revogado) {
        registrarErro(chave);
        const resta = bloqueado(chave);
        return enviar(req, res, 401, telaConvite(resta ? 'Muitas tentativas erradas. Tente de novo em ' + resta + ' minuto(s).' : 'Código inválido ou revogado. Confira e tente de novo.'));
      }
      limparErros(chave);
      const tok = crypto.randomBytes(32).toString('base64url');
      db.sessoes[sha(tok)] = { convite: c.id, criada: Date.now() };
      c.usos = (c.usos || 0) + 1; c.ultimo_uso = Date.now();
      await salvar();
      return redirecionar(req, res, '/', { 'Set-Cookie': cookie(req, 'convite_sessao', tok, SESSAO_MS / 1000) });
    }
    if (p === '/sair' && m === 'POST') {
      const tok = cookies(req).convite_sessao;
      if (tok && db.sessoes[sha(tok)]) { delete db.sessoes[sha(tok)]; await salvar(); }
      return redirecionar(req, res, '/', { 'Set-Cookie': cookie(req, 'convite_sessao', '', 0) });
    }
    if (p === '/sessao') {
      return (await sessaoJogador(req)) ? enviar(req, res, 204, '') : enviar(req, res, 401, '');
    }

    // ---- administrador ----
    if (p === '/admin' && m === 'GET') {
      const a = sessaoAdmin(req);
      return a ? enviar(req, res, 200, telaAdmin(a)) : enviar(req, res, 200, telaAdminLogin());
    }
    if (p === '/admin/entrar' && m === 'POST') {
      const chave = 'admin:' + ip(req);
      const min = bloqueado(chave);
      if (min) return enviar(req, res, 429, telaAdminLogin('Muitas tentativas erradas. Tente de novo em ' + min + ' minuto(s).'));
      const corpo = await lerCorpo(req);
      if (!igual(String(corpo.senha || ''), senhaAdmin())) {
        registrarErro(chave);
        return enviar(req, res, 401, telaAdminLogin('Senha incorreta.'));
      }
      limparErros(chave);
      const tok = crypto.randomBytes(32).toString('base64url');
      admins.set(sha(tok), { criada: Date.now(), csrf: crypto.randomBytes(24).toString('base64url') });
      return redirecionar(req, res, '/admin', { 'Set-Cookie': cookie(req, 'admin_sessao', tok) });
    }
    if (p.startsWith('/admin/')) {
      const a = sessaoAdmin(req);
      if (m !== 'POST') return redirecionar(req, res, '/admin');
      const corpo = await lerCorpo(req);
      if (!a) return enviar(req, res, 401, telaAdminLogin('Entre com a senha de administrador.'));
      if (!corpo.csrf || !igual(corpo.csrf, a.csrf)) return enviar(req, res, 403, telaAdmin(a, { msg: 'Pedido inválido. Tente de novo.' }));
      if (p === '/admin/sair') {
        admins.delete(sha(cookies(req).admin_sessao));
        return redirecionar(req, res, '/admin', { 'Set-Cookie': cookie(req, 'admin_sessao', '', 0) });
      }
      if (p === '/admin/gerar') {
        const cod = novoCodigo();
        const nome = String(corpo.nome || '').trim().slice(0, 60);
        db.convites.push({ id: crypto.randomBytes(8).toString('hex'), nome, hash: hmac('convite:' + cod), codigo_cifrado: cifrar(cod), criado: Date.now(), revogado: false, usos: 0 });
        await salvar();
        return enviar(req, res, 200, telaAdmin(a, { novo: cod, novoNome: nome }));
      }
      if (p === '/admin/revogar') {
        const c = db.convites.find((x) => x.id === corpo.id);
        if (c && !c.revogado) {
          c.revogado = true; c.revogado_em = Date.now();
          for (const [k, s] of Object.entries(db.sessoes)) if (s.convite === c.id) delete db.sessoes[k];
          await salvar();
        }
        return enviar(req, res, 200, telaAdmin(a, { msg: c ? 'Código revogado. Quem usava esse código perdeu o acesso.' : 'Código não encontrado.' }));
      }
      return enviar(req, res, 404, telaAdmin(a));
    }

    // ---- jogo (tudo protegido) ----
    const s = await sessaoJogador(req);
    if (!s) return negar(req, res);
    if (m !== 'GET' && m !== 'HEAD') return enviar(req, res, 405, 'Método não permitido', 'text/plain; charset=utf-8');
    if (p === '/' || p === '/index.html' || p === '/jogo') return enviar(req, res, 200, m === 'HEAD' ? '' : jogoParaServir());
    return enviar(req, res, 404, 'Não encontrado', 'text/plain; charset=utf-8');
  } catch (e) {
    console.error(e);
    enviar(req, res, 500, 'Erro interno', 'text/plain; charset=utf-8');
  }
});

(async () => {
  await carregar();
  servidor.listen(PORT, HOST, () => {
    console.log('Jogo com convite rodando em http://' + HOST + ':' + PORT + '/  (administração: /admin, armazenamento: ' + TIPO_STORE + ')');
    if (!ENV_SENHA) console.log('Senha de administrador no arquivo: ' + ARQ_SENHA);
  });
})().catch((e) => {
  console.error('Falha ao iniciar servidor:', e);
  process.exit(1);
});

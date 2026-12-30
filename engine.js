// Action workbench: calculation engine. Exact algebra, tensor evaluation on a diagonal metric, and variation.
// No libraries. Works in a browser and in Node.
(function (root) {
'use strict';
class Fail extends Error { constructor(kind, msg) { super(msg); this.kind = kind; } }
let deadline = Infinity;
const tick = () => { if (Date.now() > deadline) throw new Fail('time', 'The calculation passed the time limit.'); };

/* ---------- rational numbers ---------- */
const bgcd = (a, b) => { if (a < 0n) a = -a; if (b < 0n) b = -b; while (b) [a, b] = [b, a % b]; return a; };
const Q = (n, d = 1n) => { n = BigInt(n); d = BigInt(d); if (d === 0n) throw new Fail('math', 'Division by zero.'); if (d < 0n) { n = -n; d = -d; } const g = bgcd(n, d) || 1n; return { n: n / g, d: d / g }; };
const qa = (x, y) => Q(x.n * y.d + y.n * x.d, x.d * y.d), qm = (x, y) => Q(x.n * y.n, x.d * y.d), qs = (x) => x.d === 1n ? '' + x.n : x.n + '/' + x.d;
const Q0 = Q(0), Q1 = Q(1), qnum = (x) => Number(x.n) / Number(x.d);

/* ---------- expressions: sums of monomials with exact coefficients ----------
   E.t is a Map from a monomial key to { c: rational, f: [[atom, exponent E], ...] sorted by atom key } */
const atoms = new Map();
const atom = (o) => { const x = atoms.get(o.k); if (x) return x; atoms.set(o.k, o); return o; };
class E {
  constructor(t) { this.t = t; this._k = null; }
  get key() { if (this._k === null) this._k = [...this.t].map(([k, m]) => k + '#' + qs(m.c)).sort().join('+'); return this._k; }
  get zero() { return this.t.size === 0; }
  get single() { return this.t.size === 1; }
}
const fkey = (f) => { let s = ''; for (const [a, e] of f) s += a.k + '^(' + e.key + ')'; return s; };
const ZERO = new E(new Map());
const mono = (c, f) => c.n === 0n ? ZERO : new E(new Map([[fkey(f), { c, f }]]));
const num = (n, d) => mono(Q(n, d), []);
const ONE = num(1), NEG = num(-1), HALF = num(1, 2);
const isNum = (x) => x.zero ? Q0 : x.single && x.t.has('') ? x.t.get('').c : null;
const A = (a, e = ONE) => mono(Q1, [[a, e]]);
const sym = (n) => A(atom({ t: 'sym', n, k: 's:' + n }));
const V = (q, n = 0) => atom({ t: 'var', q, n, k: 'v:' + q + ':' + n });
const v = (q, n = 0) => A(V(q, n));
const SIN = atom({ t: 'ang', n: 'sin', k: '~s' }), COS = atom({ t: 'ang', n: 'cos', k: '~c' });
const EPS = atom({ t: 'eps', k: '~0' }); // a small quantity whose square is zero
const EXP = atom({ t: 'exp', k: '~e' });
const exp = (x) => x.zero ? ONE : A(EXP, x);
const fn = (name, d, a, lab) => { const k = 'f:' + name + '[' + d.join(',') + '](' + a.map((x) => x.key).join(';') + ')'; return A(atom({ t: 'fun', name, d, a, lab, k })); };
const add = (...xs) => {
  const m = new Map(xs[0].t);
  for (let i = 1; i < xs.length; i++) for (const [k, u] of xs[i].t) { const o = m.get(k); if (!o) m.set(k, u); else { const c = qa(o.c, u.c); if (c.n === 0n) m.delete(k); else m.set(k, { c, f: o.f }); } }
  return new E(m);
};
const scale = (x, c) => { if (c.n === 0n) return ZERO; const m = new Map(); for (const [k, u] of x.t) m.set(k, { c: qm(u.c, c), f: u.f }); return new E(m); };
const neg = (x) => scale(x, Q(-1)), sub = (x, y) => add(x, neg(y));
const cmp = (a, b) => a.k < b.k ? -1 : a.k > b.k ? 1 : 0;
const isInt = (q) => q && q.d === 1n;
function mulF(f, g) { // merge two factor lists; returns { f, c, extra }
  const o = []; let i = 0, j = 0, c = Q1, extra = null;
  const put = (a, e) => {
    if (e.zero) return;
    const n = isNum(e);
    if (a.t === 'num' && n) { const fl = n.n >= 0n ? n.n / n.d : -((-n.n + n.d - 1n) / n.d); if (fl !== 0n) { c = qm(c, fl > 0n ? Q(a.v ** fl) : Q(1n, a.v ** -fl)); const r = Q(n.n - fl * n.d, n.d); if (r.n === 0n) return; e = mono(r, []); } }
    if (a === COS && isInt(n) && (n.n > 1n || n.n < -1n)) { const m = n.n % 2n; (extra = extra || []).push([sub(ONE, A(SIN, num(2))), Number((n.n - m) / 2n)]); if (!m) return; o.push([a, num(m)]); return; }
    if (a === EPS && n && n.n > 1n) { c = Q0; return; }
    if (a.sq && isInt(n) && n.n > 1n) { const m = n.n % 2n; (extra = extra || []).push([a.sq(), Number((n.n - m) / 2n)]); if (m) o.push([a, ONE]); return; }
    if (a.t === 'sum' && isInt(n) && n.n > 0n) { (extra = extra || []).push([a.x, Number(n.n)]); return; }
    o.push([a, e]);
  };
  while (i < f.length || j < g.length) {
    const d = i >= f.length ? 1 : j >= g.length ? -1 : cmp(f[i][0], g[j][0]);
    if (d < 0) put(...f[i++]); else if (d > 0) put(...g[j++]); else { put(f[i][0], add(f[i][1], g[j][1])); i++; j++; }
  }
  return { f: o, c, extra };
}
let ops = 0;
function mul(...xs) {
  let r = xs[0];
  for (let i = 1; i < xs.length; i++) {
    const y = xs[i]; if (r.zero || y.zero) return ZERO;
    if (y === ONE) continue; if (r === ONE) { r = y; continue; }
    const m = new Map(); let more = null;
    for (const p of r.t.values()) for (const q of y.t.values()) {
      if ((++ops & 1023) === 0) tick();
      const z = mulF(p.f, q.f), c = qm(qm(p.c, q.c), z.c); if (c.n === 0n) continue;
      if (z.extra) { let e = mono(c, z.f); for (const [x, n] of z.extra) e = mul(e, n > 0 ? powInt(x, n) : pow(x, num(n))); more = more ? add(more, e) : e; continue; }
      const k = fkey(z.f), o = m.get(k);
      if (!o) m.set(k, { c, f: z.f }); else { const s = qa(o.c, c); if (s.n === 0n) m.delete(k); else m.set(k, { c: s, f: o.f }); }
    }
    r = new E(m); if (more) r = add(r, more);
  }
  return r;
}
function powInt(x, n) { let r = ONE, b = x; while (n) { if (n & 1) r = mul(r, b); n >>= 1; if (n) b = mul(b, b); } return r; }
const primes = (n) => { const o = []; for (let p = 2n; p * p <= n && p < 2000n; p++) while (n % p === 0n) { o.push(p); n /= p; } if (n > 1n) o.push(n); return o; };
function ratPow(c, p) { // positive rational to any exponent
  const n = isNum(p); if (isInt(n)) { const k = n.n; return mono(k >= 0n ? Q(c.n ** k, c.d ** k) : Q(c.d ** -k, c.n ** -k), []); }
  let r = ONE; for (const [l, s] of [[primes(c.n), ONE], [primes(c.d), NEG]]) for (const q of l) r = mul(r, A(atom({ t: 'num', v: q, k: '#' + String(q).padStart(12, '0') }), mul(p, s))); return r;
}
function content(x) { // common positive rational and common monomial of all terms (numeric parts of exponents)
  let g = 0n, l = 1n, com = null;
  for (const m of x.t.values()) {
    g = bgcd(g, m.c.n); l = l * m.c.d / bgcd(l, m.c.d);
    const mp = new Map(m.f.map(([a, e]) => [a, e]));
    if (!com) com = mp; else for (const [a, e] of [...com]) { const o = mp.get(a); if (!o) { com.delete(a); continue; } const d = isNum(sub(o, e)); if (!d) { com.delete(a); continue; } if (d.n < 0n) com.set(a, o); }
  }
  return { c: Q(g || 1n, l), f: [...com || []].sort((p, q) => cmp(p[0], q[0])) };
}
let DUAL = false, NORM = false, CTX = false; // NORM: sums that contain catalogue coordinates are written without inverse powers
const split = (x) => { const a = new Map(), b = new Map(); for (const [k, m] of x.t) (m.f.some(([z]) => z === EPS) ? b : a).set(k, m); return b.size ? [new E(a), new E(b)] : [x, ZERO]; };
const invMono = (c, f) => mono(Q(c.d, c.n), f.map(([a, e]) => [a, neg(e)]));
function pow(x, p) {
  const n = isNum(p); if (n && n.n === 0n) return ONE;
  if (x.zero) { if (n && n.n > 0n) return ZERO; throw new Fail('math', 'Division by zero.'); }
  if (isInt(n) && n.n > 0n && n.n <= 24n) return powInt(x, Number(n.n));
  if (DUAL) { const [y0, y1] = split(x); if (!y1.zero) { if (y0.zero) throw new Fail('math', 'A root or inverse power of a quantity that vanishes on this spacetime cannot be varied.'); return add(pow(y0, p), mul(p, pow(y0, sub(p, ONE)), y1)); } }
  if (x.single) {
    const m = [...x.t.values()][0];
    if (m.c.n > 0n || isInt(n)) {
      let r = m.c.n > 0n ? ratPow(m.c, p) : mul(ratPow(Q(-m.c.n, m.c.d), p), num(n.n % 2n === 0n ? 1 : -1));
      for (const [a, e] of m.f) r = mul(r, a.t === 'sum' ? sumPow(a.x, mul(e, p)) : A(a, mul(e, p)));
      return r;
    }
    return sumPow(x, p);
  }
  if (NORM && isInt(n)) { const lo = new Map(); for (const m of x.t.values()) for (const [a, e] of m.f) if (a.t === 'cat' && !a.sq) { const k = isNum(e); if (k && k.n < 0n && (!lo.has(a) || qnum(k) < qnum(lo.get(a)))) lo.set(a, k); } if (lo.size) { let w = ONE; for (const [a, k] of lo) w = mul(w, A(a, mono(Q(-k.n, k.d), []))); return mul(pow(mul(x, w), p), pow(w, neg(p))); } }
  const c = content(x); let y = mul(x, invMono(c.c, c.f)), s = ONE;
  if (isInt(n)) { const k0 = [...y.t.keys()].sort()[0]; if (y.t.get(k0).c.n < 0n) { y = neg(y); if (n.n % 2n !== 0n) s = NEG; } }
  return mul(s, pow(mono(c.c, c.f), p), sumPow(y, p));
}
const sumPow = (x, p) => { const n = isNum(p); if (isInt(n) && n.n > 0n) return powInt(x, Number(n.n)); return A(atom({ t: 'sum', x, k: '|(' + x.key + ')' }), p); };
const div = (x, y) => mul(x, pow(y, NEG)), sqrt = (x) => pow(x, HALF);

/* ---------- derivatives and substitution ---------- */
const BF = { ln: (x) => pow(x, NEG), sin: (x) => bf('cos', x), cos: (x) => neg(bf('sin', x)), tan: (x) => add(ONE, powInt(bf('tan', x), 2)), sinh: (x) => bf('cosh', x), cosh: (x) => bf('sinh', x), tanh: (x) => sub(ONE, powInt(bf('tanh', x), 2)) };
const bf = (name, x) => { if (name === 'exp') return exp(x); if (name === 'ln' && x === ONE) return ZERO; if (name === 'ln' && isNum(x) && qs(isNum(x)) === '1') return ZERO; return A(atom({ t: 'bf', name, a: [x], k: 'g:' + name + '(' + x.key + ')' })); };
function deriv(x, dv) { // derivation of the algebra fixed by its action dv on the variables
  const memo = new Map(), em = new Map();
  const da = (a) => { let r = memo.get(a); if (r) return r; r = ZERO;
    if (a.t === 'var' || a.t === 'ang' || a.t === 'cat') r = dv(a) || ZERO;
    else if (a.t === 'fun') a.a.forEach((u, i) => { const d = de(u); if (!d.zero) r = add(r, mul(fn(a.name, a.d.map((n, j) => n + (i === j ? 1 : 0)), a.a, a.lab), d)); });
    else if (a.t === 'bf') { const d = de(a.a[0]); if (!d.zero) r = mul(BF[a.name](a.a[0]), d); }
    else if (a.t === 'sum') r = de(a.x);
    memo.set(a, r); return r; };
  const de = (y) => { let r = em.get(y); if (r) return r; r = ZERO;
    for (const m of y.t.values()) m.f.forEach(([a, e], i) => {
      const rest = m.f.filter((_, j) => j !== i), d = a.t === 'exp' ? ZERO : da(a);
      if (!d.zero) r = add(r, mul(mono(m.c, rest), e, A1(a, sub(e, ONE)), d));
      if (isNum(e) === null) { const ed = de(e); if (!ed.zero) r = add(r, mul(mono(m.c, m.f), ed, a.t === 'exp' ? ONE : bf('ln', a.t === 'sum' ? a.x : A(a)))); }
    });
    em.set(y, r); return r; };
  return de(x);
}
const A1 = (a, e) => e.zero ? ONE : a.t === 'sum' ? sumPow(a.x, e) : A(a, e);
const dt = (x) => deriv(x, (a) => a.t === 'ang' ? null : a.q === 'r' ? (a.n ? ZERO : ONE) : v(a.q, a.n + 1)); // derivative along t, or along r on a static background
const dth = (x) => deriv(x, (a) => a === SIN ? A(COS) : a === COS ? neg(A(SIN)) : null);
const dby = (x, q, n) => deriv(x, (a) => a.q === q && a.n === n ? ONE : null);
function subst(x, f, relabel) { // f(atom) gives an expression or null
  const memo = new Map();
  const sa = (a) => { let r = memo.get(a); if (r) return r; r = f(a);
    if (!r) r = a.t === 'fun' ? ((u) => fn(a.name, a.d, u, relabel ? u.map(tex) : a.lab))(a.a.map((z) => relabel ? relabel(se(z)) : se(z))) : a.t === 'bf' ? bf(a.name, se(a.a[0])) : a.t === 'sum' ? se(a.x) : A(a);
    memo.set(a, r); return r; };
  const se = (y) => { let r = ZERO; for (const m of y.t.values()) { let p = mono(m.c, []); for (const [a, e] of m.f) p = mul(p, a.t === 'exp' ? exp(se(e)) : pow(sa(a), se(e))); r = add(r, p); } return r; };
  return se(x);
}
function walk(x, f, seen = new Set()) { for (const m of x.t.values()) for (const [a, e] of m.f) { if (!seen.has(a)) { seen.add(a); f(a); if (a.a) a.a.forEach((y) => walk(y, f, seen)); if (a.x) walk(a.x, f, seen); } if (isNum(e) === null) walk(e, f, seen); } }
const order = (x, q) => { let n = -1; walk(x, (a) => { if (a.t === 'var' && a.q === q && a.n > n) n = a.n; }); return n; };
function evalf(x, env) {
  const memo = env.memo;
  const ea = (a) => { let r = memo.get(a); if (r !== undefined) return r;
    r = a.t === 'var' ? env.v(a) : a.t === 'cat' ? env.cv(a) : a.t === 'ang' ? (a === SIN ? .6 : .8) : a.t === 'sym' ? env.s(a.n) : a.t === 'num' ? Number(a.v) : a.t === 'exp' ? Math.E : a.t === 'sum' ? ee(a.x) : a.t === 'bf' ? (a.name === 'ln' ? Math.log : Math[a.name])(ee(a.a[0])) : env.f(a, a.a.map(ee));
    memo.set(a, r); return r; };
  const ee = (y) => { let s = 0; for (const m of y.t.values()) { let p = qnum(m.c); for (const [a, e] of m.f) p *= Math.pow(ea(a), ee(e)); s += p; } return s; };
  return ee(x);
}

/* ---------- LaTeX input ---------- */
const GREEK = 'alpha beta gamma delta epsilon varepsilon zeta eta theta vartheta iota kappa lambda mu nu xi pi rho varrho sigma tau upsilon phi varphi chi psi omega Gamma Delta Theta Lambda Xi Pi Sigma Upsilon Phi Psi Omega'.split(' ');
const IDX = new Set(['\\mu', '\\nu', '\\alpha', '\\beta', '\\rho', '\\sigma', '\\lambda', '\\kappa', '\\gamma', '\\delta', '\\tau', 'a', 'b', 'c', 'd']);
const SKIP = new Set(['\\,', '\\;', '\\!', '\\:', '\\ ', '\\quad', '\\qquad', '\\left', '\\right', '\\displaystyle', '\\textstyle', '\\nonumber', '\\\\', '&', '~', '.', '\\limits']);
const FNS = { '\\ln': 'ln', '\\log': 'ln', '\\exp': 'exp', '\\sin': 'sin', '\\cos': 'cos', '\\tan': 'tan', '\\sinh': 'sinh', '\\cosh': 'cosh', '\\tanh': 'tanh' };
const uni = { φ: '\\phi', ϕ: '\\phi', μ: '\\mu', ν: '\\nu', α: '\\alpha', β: '\\beta', Λ: '\\Lambda', κ: '\\kappa', λ: '\\lambda', ξ: '\\xi', σ: '\\sigma', ρ: '\\rho', '∇': '\\nabla', '∂': '\\partial', '□': '\\Box', '−': '-', '²': '^2', '·': '\\cdot ' };
function tokenize(s) {
  s = s.replace(/[φϕμναβΛκλξσρ∇∂□−²·]/g, (c) => uni[c] + (uni[c].length > 2 ? ' ' : ''));
  s = s.replace(/%.*$/gm, '').replace(/\\int\s*(\\mathrm\s*\{\s*d\s*\}|\{\\rm d\}|\\dd|d)\s*\^\s*\{?4\}?\s*x/g, ' ').replace(/\\(begin|end)\{[^}]*\}/g, ' ');
  const out = [], re = /\\[A-Za-z]+|\\.|[0-9]|[A-Za-z]|[{}()\[\]^_+\-*\/=,'|&~.]|\s+/gy; let m, i = 0;
  while (i < s.length) { re.lastIndex = i; m = re.exec(s); if (!m) throw new Fail('syntax', 'The character “' + s[i] + '” cannot be read.'); i = re.lastIndex; const w = m[0]; if (/^\s/.test(w) || SKIP.has(w) || /^\\[bB]igg?[lrm]?$/.test(w)) { if (w === '.' && /[0-9]/.test(s[i] || '') && /[0-9]/.test(s[i - 2] || '')) out.push('.'); continue; } out.push(w); }
  return out;
}
const FIELDY = new Set(['\\phi', '\\varphi', '\\chi', '\\psi', '\\sigma', '\\pi', '\\theta', 'X', 'R', '\\mathcal{R}', 'g', '\\mathcal{G}', '\\rho', '\\Phi']);
const NOCALL = new Set(['R', '\\mathcal{R}', 'X', 'g', '\\phi', '\\varphi', '\\mathcal{G}']);
function parse(src) {
  let T = tokenize(src); const eq = T.indexOf('='); if (eq >= 0) T = T.slice(eq + 1);
  if (!T.length) throw new Fail('syntax', 'Write an action first.');
  const vec = new Set(), diffd = new Set();
  for (let i = 0; i < T.length; i++) { // symbols that carry a single lower index, and symbols that are differentiated
    if (T[i + 1] === '_') { const g = grab(i + 2); if (g.length === 1 && IDX.has(g[0]) && !['\\partial', '\\nabla'].includes(T[i])) vec.add(T[i]); }
    if (T[i] === '\\partial' || T[i] === '\\nabla') { let j = i + 1; while (T[j] === '_' || T[j] === '^') j = j + 1 + (T[j + 1] === '{' ? grab(j + 1).length + 2 : 1); if (T[j]) diffd.add(T[j]); }
    if (T[i] === '\\Box' && T[i + 1]) diffd.add(T[i + 1]);
  }
  const low = new Set(); // index letters that occur in a lower position somewhere
  for (let i = 0; i < T.length; i++) if (T[i] === '_') { const g = grab(i + 1); if (g.every((x) => IDX.has(x))) g.forEach((x) => low.add(x)); }
  const upIdx = (k, g) => vec.has(k) || k === 'A' || (low.has(g[0]) && !FIELDY.has(k) && !/^[aMmGe]$/.test(k) && k !== '\\Lambda');
  function grab(i) { if (T[i] !== '{') return T[i] ? [T[i]] : []; let d = 0, o = []; for (; i < T.length; i++) { if (T[i] === '{') { if (d++) o.push('{'); } else if (T[i] === '}') { if (!--d) return o; o.push('}'); } else o.push(T[i]); } throw new Fail('syntax', 'A closing brace } is missing.'); }
  let p = 0; const pk = () => T[p], nx = () => T[p++], CL = { '(': ')', '[': ']', '{': '}' };
  const want = (c) => { if (T[p] !== c) throw new Fail('syntax', T[p] ? 'Expected “' + c + '” but found “' + T[p] + '”.' : 'A closing “' + c + '” is missing.'); p++; };
  const group = () => { const g = grab(p); p += T[p] === '{' ? g.length + 2 : 1; if (!g.length) return g; return g; };
  const subParse = (toks) => { const S = T, q = p; T = toks; p = 0; if (!toks.length) throw new Fail('syntax', 'There is an empty pair of braces.'); const r = expr(); if (p < T.length) throw new Fail('syntax', 'Unexpected “' + T[p] + '”.'); T = S; p = q; return r; };
  const arg = () => { if (pk() === undefined) throw new Fail('syntax', 'An argument is missing at the end.'); return subParse(group()); };
  function expr() { const a = []; let s = 1; if (pk() === '+' || pk() === '-') s = nx() === '-' ? -1 : 1; for (;;) { const t = term(); a.push(s < 0 ? { t: 'neg', x: t } : t); if (pk() === '+' || pk() === '-') s = nx() === '-' ? -1 : 1; else break; } return a.length === 1 ? a[0] : { t: 'add', a }; }
  const ends = new Set([undefined, '+', '-', ')', ']', '}', ',', '=', '|']);
  function term() { const a = []; for (;;) { const k = pk(); if (k === '*' || k === '\\cdot' || k === '\\times') { nx(); continue; } if (k === '/') { nx(); if (!a.length) throw new Fail('syntax', 'There is nothing before “/”.'); const b = factor(); const l = a.pop(); a.push({ t: 'div', a: l, b }); continue; } if (ends.has(k)) break; a.push(factor()); } if (!a.length) throw new Fail('syntax', pk() === undefined ? 'The action ends too early.' : 'Something is missing before “' + pk() + '”.'); return a.length === 1 ? a[0] : { t: 'mul', a }; }
  const exponent = (x) => { while (pk() === '^') { nx(); const e = arg(); x = { t: 'pow', x: x.t === 'neg' && isG(x.x) ? { t: 'absg' } : x, e }; } return x; };
  const isG = (x) => x && x.t === 'sym' && x.name === 'g' && !x.ix.length;
  function op(name) {
    let ix = null, two = false;
    while (pk() === '_' || pk() === '^') { const up = nx() === '^', g = group(); if (g.length === 1 && IDX.has(g[0])) { if (ix) throw new Fail('syntax', 'Write one index per derivative, such as \\nabla_\\mu\\nabla_\\nu.'); ix = { n: g[0], up }; } else if (up && g.join('') === '2') two = true; else throw new Fail('syntax', 'The index “' + g.join('') + '” on a derivative is not a spacetime index.'); }
    if (ends.has(pk())) throw new Fail('syntax', 'A derivative has nothing to act on.');
    if (!ix && !two) throw new Fail('syntax', 'Give the derivative an index, or write (\\partial\\phi)^2.');
    const x = factor(); return two ? { t: 'box', x } : { t: 'd', op: name, ix, x };
  }
  function factor() {
    const k = nx();
    if (/^[0-9]$/.test(k)) { let s = k; while (/^[0-9.]$/.test(pk() || '')) s += nx(); const [i, f = ''] = s.split('.'); return exponent({ t: 'num', v: Q(BigInt(i + f), 10n ** BigInt(f.length)) }); }
    if (k === '(' || k === '[') {
      if ((pk() === '\\partial' || pk() === '\\nabla') && T[p + 1] !== '_' && T[p + 1] !== '^') { const o = nx(), x = factor(); want(CL[k]); if (pk() !== '^') throw new Fail('syntax', 'Write (\\partial\\phi)^2 with its square.'); nx(); const e = arg(), n = e.t === 'num' && e.v; if (!n || n.d !== 1n || n.n % 2n || n.n <= 0n) throw new Fail('syntax', '(\\partial\\phi) needs an even power.'); const d = { t: 'dsq', op: o, x }; return n.n === 2n ? d : { t: 'pow', x: d, e: { t: 'num', v: Q(n.n / 2n) } }; }
      const x = expr(); want(CL[k]); return exponent(x.t === 'add' || x.t === 'neg' ? x : { t: 'par', x });
    }
    if (k === '{') { p--; const x = arg(); return exponent(x); }
    if (k === '|') { const x = expr(); want('|'); if (!isG(x) && !(x.t === 'neg' && isG(x.x))) throw new Fail('syntax', 'Absolute values are only read for |g|.'); return exponent({ t: 'absg' }); }
    if (/^\\[dt]?frac$/.test(k)) { const a = arg(); if (T[p] === '{' ? grab(p).includes('\\Box') : pk() === '\\Box') throw new Fail('nonlocal', 'An inverse \\Box is nonlocal.'); const b = arg(); return exponent({ t: 'div', a, b, fr: 1 }); }
    if (k === '\\sqrt') { let n = null; if (pk() === '[') { nx(); n = expr(); want(']'); } let x = arg(); if (x.t === 'neg' && isG(x.x) || isG(x)) x = { t: 'absg' }; return exponent({ t: 'sqrt', x, n }); }
    if (k === '\\partial' || k === '\\nabla') return op(k);
    if (k === '\\Box' || k === '\\square') { let n = 1; if (pk() === '^') { nx(); const e = group().join(''); if (/^-/.test(e)) throw new Fail('nonlocal', 'An inverse \\Box is nonlocal.'); n = +e; if (!(n > 0 && n < 5)) throw new Fail('syntax', 'The power of \\Box cannot be read.'); } if (ends.has(pk())) throw new Fail('syntax', '\\Box has nothing to act on.'); let x = factor(); while (n--) x = { t: 'box', x }; return x; }
    if (FNS[k]) { let e = null; if (pk() === '^') { nx(); e = arg(); } let x; if (pk() === '(' || pk() === '[') { const o = nx(); x = expr(); want(CL[o]); } else x = factor(); const r = { t: 'bf', name: FNS[k], x }; return e ? { t: 'pow', x: r, e } : r; }
    if (k === '\\slashed' || (k === '\\bar' && grab(p)[0] === '\\psi')) throw new Fail('fermion', 'Fermions need a tetrad.');
    if (k === '\\dot' || k === '\\ddot') throw new Fail('syntax', 'Write derivatives covariantly, such as \\partial_\\mu\\phi. The app chooses the time dependence.');
    let name;
    if (['\\mathcal', '\\mathrm', '\\hat', '\\tilde', '\\bar', '\\mathbf', '\\mathsf', '\\rm', '\\text', '\\mathscr', '\\overline'].includes(k)) name = k + '{' + group().join('') + '}';
    else if (/^[A-Za-z]$/.test(k) || (k[0] === '\\' && GREEK.includes(k.slice(1)))) name = k;
    else if (ends.has(k)) throw new Fail('syntax', 'Unexpected “' + (k || 'end') + '”.');
    else throw new Fail('syntax', '“' + k + '” is not something the app can read yet.');
    if (name === 'e' && pk() === '^') { nx(); return { t: 'bf', name: 'exp', x: arg() }; }
    const ix = []; let e = null, pr = 0, sb = '';
    for (;;) {
      const w = pk();
      if (w === "'") { nx(); pr++; continue; }
      if (w === '{' && T[p + 1] === '}') { p += 2; continue; }
      if (w === '_') { nx(); const g = group(); if (g.length && g.every((x) => IDX.has(x)) && !(name === 'f' || name === 'm')) g.forEach((n) => ix.push({ n, up: false })); else sb = g.join('').replace(/\\rm/g, '\\rm '); continue; }
      if (w === '^') { nx(); if (T[p] === '\\prime') { nx(); pr++; continue; } const g = group(), all = g.length && g.every((x) => IDX.has(x)); if (all && (g.length > 1 || ix.length || upIdx(k, g) || (T[p] === '{' && T[p + 1] === '}'))) { g.forEach((n) => ix.push({ n, up: true })); continue; } const pw = subParse(g); if (e) throw new Fail('syntax', 'There are two powers in a row on ' + name + '.'); e = pw; continue; }
      break;
    }
    if (sb) name += '_{' + sb + '}';
    let r = null;
    if (pk() === '(' && !ix.length && (!e || pr) && !NOCALL.has(name)) {
      const q = p; nx(); const as = []; let ok = true;
      try { for (;;) { as.push(expr()); if (pk() === ',') { nx(); continue; } want(')'); break; } } catch (z) { if (z.kind !== 'syntax') throw z; ok = false; }
      const simple = (x) => x.t === 'neg' ? simple(x.x) : x.t === 'par' ? simple(x.x) : x.t === 'sym' && !x.ix.length && (FIELDY.has(x.name) || diffd.has(x.name));
      if (ok && as.every(simple)) { r = { t: 'fun', name, pr, a: as }; if (pr && as.length > 1) throw new Fail('syntax', 'A prime is ambiguous for a function of two variables.'); } else p = q;
    }
    if (!r) { if (pr) throw new Fail('syntax', 'The prime on ' + name + ' needs an argument, such as ' + name + "'(\\phi)."); r = { t: 'sym', name, ix }; }
    if (e) r = { t: 'pow', x: r, e };
    return r.t === 'pow' ? r : exponent(r);
  }
  const r = expr(); if (p < T.length) throw new Fail('syntax', T[p] === ')' || T[p] === ']' || T[p] === '}' ? 'There is a closing “' + T[p] + '” too many.' : 'Unexpected “' + T[p] + '”.');
  return r;
}
const kids = (n) => n.t === 'add' || n.t === 'mul' || n.t === 'fun' ? n.a : n.t === 'div' ? [n.a, n.b] : n.t === 'pow' ? [n.x, n.e] : n.t === 'sqrt' ? (n.n ? [n.x, n.n] : [n.x]) : n.x ? [n.x] : [];

/* ---------- LaTeX output of the input tree, and change of sign convention ---------- */
function show(n, lv = 0) { // lv 0 sum, 1 product, 2 power base
  const w = (s, l) => l < lv ? '\\left(' + s + '\\right)' : s, ixs = (ix) => { let s = '', c = null, b = []; const fl = () => { if (b.length) s += (c ? '^{' : '_{') + b.join('') + '}'; }; ix.forEach((i, j) => { if (i.up !== c) { fl(); if (j) s += '{}'; b = []; c = i.up; } b.push(i.n); }); fl(); return s; };
  switch (n.t) {
    case 'num': return n.v.d === 1n ? '' + n.v.n : '\\tfrac{' + n.v.n + '}{' + n.v.d + '}';
    case 'sym': return n.name + ixs(n.ix);
    case 'absg': return lv >= 2 ? '(-g)' : '-g';
    case 'neg': return w('-' + show(n.x, 1), 0);
    case 'par': return show(n.x, lv);
    case 'add': return w(n.a.map((x, i) => (i && x.t !== 'neg' ? '+' : '') + show(x, x.t === 'neg' ? 0 : 0)).join(''), 0);
    case 'mul': return w(n.a.map((x) => show(x, 1)).join('\\,').replace(/(\\tfrac\{[^{}]*\}\{[^{}]*\})\\,/g, '$1'), 1);
    case 'div': return n.a.t === 'num' && n.b.t === 'num' ? '\\tfrac{' + show(n.a) + '}{' + show(n.b) + '}' : '\\frac{' + show(n.a) + '}{' + show(n.b) + '}';
    case 'pow': { let b = n.x; while (b.t === 'par') b = b.x; if (['d', 'box', 'mul', 'div', 'neg'].includes(b.t)) return '\\left(' + show(b) + '\\right)^{' + show(n.e) + '}'; } return n.x.t === 'sym' && n.x.ix.length ? '\\left(' + show(n.x) + '\\right)^{' + show(n.e) + '}' : n.x.t === 'fun' ? show(n.x) + '^{' + show(n.e) + '}' : n.x.t === 'dsq' ? '(' + n.x.op + show(n.x.x, 2) + ')^{' + show({ t: 'num', v: qm(n.e.v, Q(2)) }) + '}' : show(n.x, 2) + '^{' + show(n.e) + '}';
    case 'sqrt': return '\\sqrt' + (n.n ? '[' + show(n.n) + ']' : '') + '{' + show(n.x) + '}';
    case 'fun': return n.name + "'".repeat(n.pr) + '(' + n.a.map((x) => show(x)).join(',') + ')';
    case 'bf': return n.name === 'exp' ? 'e^{' + show(n.x) + '}' : '\\' + n.name + '\\left(' + show(n.x) + '\\right)';
    case 'd': return n.op + ixs([n.ix]) + show(n.x, 2);
    case 'box': return '\\Box ' + show(n.x, 2);
    case 'dsq': return '(' + n.op + show(n.x, 2) + ')^2';
  }
}
function flip(n, fs, fc) { // the same physics written with the signature (fs = -1) or the Ricci sign (fc = -1) reversed
  const ng = (x) => x.t === 'neg' ? x.x : { t: 'neg', x }, g = (x) => flip(x, fs, fc), sg = (s, x) => s < 0 ? ng(x) : x;
  switch (n.t) {
    case 'sym': { let s = 1; const r = n.ix.length, u = n.ix.filter((i) => i.up).length; if (r === 0) s = n.name === 'R' || n.name === '\\mathcal{R}' ? fs * fc : 1; else if (n.name !== '\\delta') { if (n.name === 'g') s = fs; else if (n.name === 'G' && r === 2) s = fc; else if ((n.name === 'R' || n.name === '\\mathcal{R}') && r === 2) s = fc; else if (r === 4 && 'RC'.includes(n.name)) s = fs * fc; if (u % 2) s *= fs; } return sg(s, n); }
    case 'neg': return ng(g(n.x));
    case 'par': { const x = g(n.x); return x.t === 'neg' ? { t: 'neg', x: { t: 'par', x: x.x } } : { t: 'par', x }; }
    case 'add': return { t: 'add', a: n.a.map(g) };
    case 'mul': { let s = 1; const a = n.a.map((x) => { const y = g(x); if (y.t === 'neg') { s = -s; return y.x; } return y; }); return sg(s, { t: 'mul', a }); }
    case 'div': { let s = 1; const f = (x) => { const y = g(x); if (y.t === 'neg') { s = -s; return y.x; } return y; }; const a = f(n.a), b = f(n.b); return sg(s, { ...n, a, b }); }
    case 'pow': { const x = g(n.x); if (x.t === 'neg' && n.x.t !== 'neg' && n.e.t === 'num' && n.e.v.d === 1n) return sg(n.e.v.n % 2n === 0n ? 1 : -1, { ...n, x: x.x }); return { ...n, x }; }
    case 'fun': return { ...n, a: n.a.map(g) };
    case 'd': { const x = g(n.x); let s = n.ix.up ? fs : 1, y = x; if (x.t === 'neg') { s = -s; y = x.x; } return sg(s, { ...n, x: y }); }
    case 'box': { const x = g(n.x); return x.t === 'neg' ? sg(-fs, { ...n, x: x.x }) : sg(fs, { ...n, x }); }
    case 'dsq': return sg(fs, n);
    case 'sqrt': case 'bf': return { ...n, x: g(n.x) };
    default: return n;
  }
}

/* ---------- what the symbols mean ---------- */
const TWO = { g: 'metric', R: 'ricci2', '\\mathcal{R}': 'ricci2', G: 'einstein', '\\delta': 'kron' };
const TAKEN = { flrw: ['N', 'a', 'H'], bianchi: ['N', 'a', 'H'], sph: ['u', 'w', 'r'] };
function symbols(ast, defs = {}, over = {}, bg = 'flrw') {
  const S = new Map(), get = (name, r) => { const k = name + '|' + r; if (!S.has(k)) S.set(k, { id: k, name, rank: r, diff: false, arg: false, fun: null }); return S.get(k); };
  (function go(n, inD, inA) {
    if (n.t === 'sym') { const o = get(n.name, n.ix.length); if (inD) o.diff = true; if (inA) o.arg = true; return; }
    if (n.t === 'fun') { const o = get(n.name, 'f' + n.a.length); o.fun = n.a.map((x) => show(x)); n.a.forEach((x) => go(x, false, true)); return; }
    if (n.t === 'absg') { get('g', 0); return; }
    const d = n.t === 'd' || n.t === 'box' || n.t === 'dsq'; kids(n).forEach((x) => go(x, inD || d, false));
  })(ast, false, false);
  for (const d of Object.values(defs)) if (d.ast) for (const o of symbols(d.ast, {}, over, bg)) if (!S.has(o.id)) S.set(o.id, o); else { const z = S.get(o.id); z.diff = z.diff || o.diff; }
  const out = [];
  for (const o of S.values()) {
    if (o.rank === 0 && TAKEN[bg].includes(o.name)) throw new Fail('symbol', 'The letter ' + o.name + ' already belongs to the metric (' + TAKEN[bg].join(', ') + '). Rename yours, for example ' + o.name + '_0.');
    const n = o.name, set = (kind, what, why, st = 'ok', ch = null) => Object.assign(o, { kind, what, why, st, ch });
    if (o.fun) set('fun', 'Free function', 'Written with an argument, so it is kept general.');
    else if (defs[n] && defs[n].rank === o.rank) set('def', 'Your definition', 'Built from other fields, so it follows them in the variation.');
    else if (o.rank === 0) {
      if (n === 'R' || n === '\\mathcal{R}') set('ricci', 'Ricci scalar', 'Built from the metric.');
      else if (n === 'X') set('kin', 'Kinetic term of the scalar', 'X = ∓½(∂φ)², with the sign that makes it φ̇²/2N².');
      else if (n === 'g') set('det', 'Determinant of the metric', 'Always taken as |det g|.');
      else if (n === '\\mathcal{G}') set('gb', 'Gauss–Bonnet term', 'R² − 4 Ric² + Riem².');
      else if (o.diff) set('scalar', 'Scalar field', 'No index, and it is differentiated.');
      else if (o.arg || n === '\\phi' || n === '\\varphi') set('scalar', 'Scalar field', o.arg ? 'A function depends on it.' : 'The usual name of a scalar field.', 'ok', ['scalar', 'const']);
      else set('const', 'Constant', 'No index, and it is never differentiated.', ['\\chi', '\\sigma', '\\psi', '\\pi', '\\theta', '\\lambda', '\\Phi', 'N'].includes(n) ? 'ask' : 'ok', ['const', 'scalar']);
    } else if (o.rank === 1) set('vector', 'Vector field', 'One index, so it is a vector.');
    else if (o.rank === 2 && TWO[n]) set(TWO[n], { metric: 'Metric', ricci2: 'Ricci tensor', einstein: 'Einstein tensor', kron: 'Kronecker delta' }[TWO[n]], 'The usual name of this tensor.');
    else if (o.rank === 4 && (n === 'R' || n === 'C' || n === '\\mathcal{R}')) set(n === 'C' ? 'weyl' : 'riemann', n === 'C' ? 'Weyl tensor' : 'Riemann tensor', 'The usual name of this tensor.');
    else if (o.rank === 2 && n === 'F') set('fs', 'Field strength of A', 'The usual name for ∇_μA_ν − ∇_νA_μ. The vector is varied.');
    else if (o.rank === 2) set('ask', 'Two-index object', 'Two indices, but the action does not say where it comes from.', 'ask', ['fs', 'define']);
    else set('bad', 'Unknown object with ' + o.rank + ' indices', 'Define it from other tensors.', 'ask', ['define']);
    if (over[o.id] && o.ch) { const k = over[o.id]; if (k === 'scalar') set('scalar', 'Scalar field', 'You chose this.', 'ok', o.ch); if (k === 'const') set('const', 'Constant', 'You chose this.', 'ok', o.ch); if (k === 'fs') set('fs', 'Field strength of a vector', 'You chose this. The vector is varied.', 'ok', o.ch); }
    out.push(o);
  }
  return out;
}

/* ---------- tensors on a diagonal metric that depends on t ---------- */
const DIM = 4;
function geometry(bg, s, c) {
  const sph = bg === 'sph', u = v('u'), w = v('w'), q = v('\\varrho');
  const N = v('N'), a = v('a'), b1 = v('\\beta_1'), b2 = v('\\beta_2'), sp = bg === 'flrw' ? [ZERO, ZERO, ZERO] : [b1, b2, neg(add(b1, b2))];
  const g = sph ? [mul(num(-s), u), mul(num(s), pow(w, NEG)), mul(num(s), q, q), mul(num(s), q, q, A(SIN, num(2)))] : [mul(num(-s), N, N), ...sp.map((b) => mul(num(s), a, a, exp(scale(b, Q(2)))))], gi = g.map((x) => pow(x, NEG));
  const D = (i, x) => sph ? (i === 1 ? dt(x) : i === 2 ? dth(x) : ZERO) : i === 0 ? dt(x) : ZERO, R4 = [0, 1, 2, 3];
  const Gam = R4.map((r) => R4.map((m) => R4.map((n) => { let x = ZERO; if (r === n) x = add(x, D(m, g[r])); if (r === m) x = add(x, D(n, g[r])); if (m === n) x = sub(x, D(r, g[m])); return mul(HALF, gi[r], x); })));
  let _r4, _r2, _r0, _gb;
  const riem = () => _r4 || (_r4 = R4.map((r) => R4.map((q) => R4.map((m) => R4.map((n) => { let x = sub(D(m, Gam[r][n][q]), D(n, Gam[r][m][q])); for (const l of R4) x = add(x, mul(Gam[r][m][l], Gam[l][n][q]), neg(mul(Gam[r][n][l], Gam[l][m][q]))); return mul(num(c), x); }))))); // R^r_qmn
  const ric = () => _r2 || (_r2 = R4.map((q) => R4.map((n) => R4.reduce((x, m) => add(x, riem()[m][q][m][n]), ZERO))));
  const scal = () => _r0 || (_r0 = R4.reduce((x, m) => add(x, mul(gi[m], ric()[m][m])), ZERO));
  const gb = () => { if (_gb) return _gb; let x = mul(scal(), scal()); for (const m of R4) for (const n of R4) { const u = ric()[m][n]; if (!u.zero) x = sub(x, mul(num(4), gi[m], gi[n], u, u)); } for (const r of R4) for (const q of R4) for (const m of R4) for (const n of R4) { const u = riem()[r][q][m][n]; if (!u.zero) x = add(x, mul(g[r], gi[q], gi[m], gi[n], u, u)); } return _gb = x; };
  return { bg, s, c, g, gi, Gam, D, riem, ric, scal, gb, det: sph ? mul(u, pow(w, NEG), powInt(q, 4), A(SIN, num(2))) : mul(N, N, powInt(a, 6)), sph, vars: sph ? ['u', 'w', '\\varrho'] : bg === 'flrw' ? ['N', 'a'] : ['N', 'a', '\\beta_1', '\\beta_2'] };
}
const nm = (x) => x.replace(/^\\/, '');
function evaluator(geo, syms, defs) {
  const kind = new Map(syms.map((o) => [o.id, o])), used = new Set(), cache = new Map(), sc = syms.filter((o) => o.kind === 'scalar').map((o) => o.name);
  const vecOf = (n) => n === 'F' ? 'A' : 'A^{(' + n + ')}', phi = sc.includes('\\phi') ? '\\phi' : sc[0] || '\\phi';
  const R4 = [0, 1, 2, 3], S = (x) => ({ ix: [], v: [x] }), field = (n) => { used.add(n); return geo.mat ? geo.field(n) : v(n); }, off = (I) => I.reduce((s, i) => s * DIM + i, 0);
  const act = (T, r, k, M) => { const o = []; each(r, (I) => { let x = ZERO; for (const l of R4) { const m = M[I[k]][l]; if (m.zero) continue; const J = I.slice(); J[k] = l; const y = T[off(J)]; if (!y.zero) x = add(x, mul(m, y)); } o.push(x); }); return o; };
  const vcomp = (n) => { if (geo.mat) return R4.map((i) => field(n + '_{' + geo.names[i] + '}')); const c = [field(n + '_0'), ZERO, ZERO, ZERO]; if (geo.sph) c[1] = field(n + '_r'); else if (geo.bg !== 'flrw') c[1] = field(n + '_1'); return c; };
  function each(r, f) { const I = new Array(r).fill(0), n = DIM ** r; for (let k = 0; k < n; k++) { f(I, k); for (let j = r - 1; j >= 0; j--) { if (++I[j] < DIM) break; I[j] = 0; } } }
  function down(name, r) { // components with all indices down
    const id = name + '|' + r; if (cache.has(id)) return cache.get(id); const k = kind.get(id), o = []; let f;
    if (!k) throw new Fail('symbol', 'The symbol ' + name + ' has no meaning yet.');
    if (geo.mat && ['metric', 'einstein', 'riemann', 'weyl'].includes(k.kind)) { const G = geo.gm, rl = k.kind[0] === 'r' || k.kind === 'weyl' ? geo.low() : null;
      f = k.kind === 'metric' ? (I) => G[I[0]][I[1]] : k.kind === 'einstein' ? (I) => sub(geo.ric()[I[0]][I[1]], mul(HALF, G[I[0]][I[1]], geo.scal())) : k.kind === 'riemann' ? (I) => rl[off(I)] : ([a, b, c, d]) => { const g = (i, j) => G[i][j], r = (i, j) => geo.ric()[i][j]; return add(rl[off([a, b, c, d])], mul(num(-1, 2), add(mul(g(a, c), r(b, d)), neg(mul(g(a, d), r(b, c))), neg(mul(g(b, c), r(a, d))), mul(g(b, d), r(a, c)))), mul(num(1, 6), geo.scal(), sub(mul(g(a, c), g(b, d)), mul(g(a, d), g(b, c))))); }; }
    else if (k.kind === 'metric') f = (I) => I[0] === I[1] ? geo.g[I[0]] : ZERO;
    else if (k.kind === 'ricci2') f = (I) => geo.ric()[I[0]][I[1]];
    else if (k.kind === 'einstein') f = (I) => I[0] === I[1] ? sub(geo.ric()[I[0]][I[0]], mul(HALF, geo.g[I[0]], geo.scal())) : geo.ric()[I[0]][I[1]];
    else if (k.kind === 'riemann') f = (I) => mul(geo.g[I[0]], geo.riem()[I[0]][I[1]][I[2]][I[3]]);
    else if (k.kind === 'weyl') f = ([a, b, c, d]) => { const g = (i, j) => i === j ? geo.g[i] : ZERO, r = (i, j) => geo.ric()[i][j]; return add(mul(geo.g[a], geo.riem()[a][b][c][d]), mul(num(-1, 2), add(mul(g(a, c), r(b, d)), neg(mul(g(a, d), r(b, c))), neg(mul(g(b, c), r(a, d))), mul(g(b, d), r(a, c)))), mul(num(1, 6), geo.scal(), sub(mul(g(a, c), g(b, d)), mul(g(a, d), g(b, c))))); };
    else if (k.kind === 'vector') { const c = vcomp(name); f = (I) => c[I[0]]; }
    else if (k.kind === 'fs') { const c = vcomp(vecOf(name)); f = (I) => sub(geo.D(I[0], c[I[1]]), geo.D(I[1], c[I[0]])); }
    else if (k.kind === 'def') { const d = defs[name], t = order4(ev(d.ast), d.ix); f = (I) => t.v[off(I)]; }
    else throw new Fail('symbol', 'Tell the app what ' + name + ' is.');
    each(r, (I) => o.push(f(I.slice()))); cache.set(id, o); return o;
  }
  const order4 = (T, ix) => { // bring the free indices into a given order, all down
    if (T.ix.length !== ix.length) throw new Fail('index', 'The definition has different free indices on its two sides.');
    const pos = ix.map((n) => { const j = T.ix.findIndex((i) => i.n === n.n); if (j < 0) throw new Fail('index', 'The index ' + nm(n.n) + ' is missing on the right side of a definition.'); return j; }), o = [];
    if (geo.mat) { let w = T.v; T.ix.forEach((i, j) => { if (i.up) w = act(w, T.ix.length, j, geo.gm); }); T = { ix: T.ix.map((i) => ({ n: i.n, up: false })), v: w }; }
    each(ix.length, (I) => { const J = new Array(ix.length); pos.forEach((j, i) => { J[j] = I[i]; }); let x = T.v[off(J)]; T.ix.forEach((i, j) => { if (i.up) x = mul(x, geo.g[J[j]]); }); o.push(x); });
    return { ix: ix.map((n) => ({ n: n.n, up: false })), v: o };
  };
  const chk = (a, b) => { if (a.up === b.up) throw new Fail('index', 'The index ' + nm(a.n) + ' appears twice ' + (a.up ? 'up' : 'down') + '. One of them must be ' + (a.up ? 'down' : 'up') + '.'); };
  function trace(T) { for (let i = 0; i < T.ix.length; i++) for (let j = i + 1; j < T.ix.length; j++) if (T.ix[i].n === T.ix[j].n) { chk(T.ix[i], T.ix[j]); const ix = T.ix.filter((_, k) => k !== i && k !== j), o = []; each(ix.length, (I) => { let x = ZERO; for (const m of R4) { const J = I.slice(); J.splice(i, 0, m); J.splice(j, 0, m); x = add(x, T.v[off(J)]); } o.push(x); }); return trace({ ix, v: o }); } return T; }
  function times(P, W) {
    if (!P.ix.length) { const x = P.v[0]; return { ix: W.ix, v: W.v.map((y) => mul(x, y)) }; }
    if (!W.ix.length) { const x = W.v[0]; return { ix: P.ix, v: P.v.map((y) => mul(y, x)) }; }
    const com = []; P.ix.forEach((a, i) => { const j = W.ix.findIndex((b) => b.n === a.n); if (j >= 0) { chk(a, W.ix[j]); com.push([i, j]); } });
    const fi = P.ix.map((_, i) => i).filter((i) => !com.some((c) => c[0] === i)), fj = W.ix.map((_, j) => j).filter((j) => !com.some((c) => c[1] === j)), ix = [...fi.map((i) => P.ix[i]), ...fj.map((j) => W.ix[j])], o = [];
    each(ix.length, (I) => { let x = ZERO; const J = new Array(P.ix.length), K = new Array(W.ix.length); fi.forEach((i, n) => { J[i] = I[n]; }); fj.forEach((j, n) => { K[j] = I[fi.length + n]; }); each(com.length, (C) => { com.forEach(([i, j], n) => { J[i] = K[j] = C[n]; }); const y = P.v[off(J)]; if (y.zero) return; const z = W.v[off(K)]; if (!z.zero) x = add(x, mul(y, z)); }); o.push(x); });
    return { ix, v: o };
  }
  function cov(T, i, partial) { // derivative of T; the new index is i
    const r = T.ix.length, o = [], D = geo.D;
    each(r + 1, (I) => { const m = I[0], J = I.slice(1); let x = D(m, T.v[off(J)]); if (!partial) T.ix.forEach((a, k) => { for (const l of R4) { const J2 = J.slice(); J2[k] = l; const G = a.up ? geo.Gam[J[k]][m][l] : geo.Gam[l][m][J[k]]; if (!G.zero) { const y = T.v[off(J2)]; if (!y.zero) x = add(x, a.up ? mul(G, y) : neg(mul(G, y))); } } }); if (i.up && !geo.mat) x = mul(x, geo.gi[m]); o.push(x); });
    return trace({ ix: [i, ...T.ix], v: i.up && geo.mat ? act(o, r + 1, 0, geo.gim) : o });
  }
  const names = (n, m = new Map()) => { // how often each index appears in one product
    if (n.t === 'sym') n.ix.forEach((i) => m.set(i.n, (m.get(i.n) || 0) + 1)); if (n.t === 'd') m.set(n.ix.n, (m.get(n.ix.n) || 0) + 1);
    if (n.t === 'add') { const u = new Map(); n.a.forEach((x) => { const w = names(x); const free = [...w].filter((e) => e[1] === 1); free.forEach(([k]) => u.set(k, 1)); }); u.forEach((c, k) => m.set(k, (m.get(k) || 0) + 1)); } else if (n.t !== 'fun' && n.t !== 'pow') kids(n).forEach((x) => names(x, m)); return m; };
  let fresh = 0;
  function ev(n) {
    tick();
    switch (n.t) {
      case 'num': return S(mono(n.v, []));
      case 'absg': return S(geo.det);
      case 'par': return ev(n.x);
      case 'neg': { const T = ev(n.x); return { ix: T.ix, v: T.v.map(neg) }; }
      case 'add': { let T = null; n.a.forEach((x, i) => { const U = ev(x); if (!T) { T = U; return; } const a = T.ix.map((q) => q.n + (q.up ? '^' : '_')).sort().join(), b = U.ix.map((q) => q.n + (q.up ? '^' : '_')).sort().join(); if (a !== b) throw new Fail('index', 'Term ' + (i + 1) + ' of a sum has different free indices from the first term.'); const pos = T.ix.map((q) => U.ix.findIndex((w) => w.n === q.n)), o = []; each(T.ix.length, (I) => { const J = new Array(I.length); pos.forEach((j, k) => { J[j] = I[k]; }); o.push(add(T.v[off(I)], U.v[off(J)])); }); T = { ix: T.ix, v: o }; }); return T; }
      case 'mul': { for (const [k, c] of names(n)) if (c > 2) throw new Fail('index', 'The index ' + nm(k) + ' appears ' + c + ' times in one term. Rename one pair.'); return n.a.map(ev).sort((p, q) => (p.ix.length === 0) - (q.ix.length === 0)).reduce(times); }
      case 'div': { const b = ev(n.b); if (b.ix.length) throw new Fail('index', 'A denominator has a free index.'); const T = ev(n.a), i = pow(b.v[0], NEG); return { ix: T.ix, v: T.v.map((x) => mul(x, i)) }; }
      case 'pow': { const b = ev(n.x), e = ev(n.e); if (b.ix.length || e.ix.length) throw new Fail('index', 'A power needs an object without free indices.'); return S(pow(b.v[0], e.v[0])); }
      case 'sqrt': { const b = ev(n.x); if (b.ix.length) throw new Fail('index', 'A square root needs an object without free indices.'); return S(pow(b.v[0], n.n ? pow(ev(n.n).v[0], NEG) : HALF)); }
      case 'bf': { const b = ev(n.x); if (b.ix.length) throw new Fail('index', 'The argument of ' + n.name + ' has a free index.'); if (geo.mat) { const [y, e] = split(simp(b.v[0])); if (!e.zero) return S(add(bf(n.name, y), mul(n.name === 'exp' ? exp(y) : BF[n.name](y), e))); } return S(bf(n.name, b.v[0])); }
      case 'fun': if (geo.mat) { const d0 = n.a.map(() => n.pr), z = n.a.map((x) => split(simp(ev(x).v[0]))), a0 = z.map((p) => p[0]), lb = a0.map(tex); let x = fn(n.name, d0, a0, lb); z.forEach(([, e], i) => { if (!e.zero) x = add(x, mul(fn(n.name, d0.map((k, j) => k + (i === j ? 1 : 0)), a0, lb), e)); }); return S(x); }
        return S(fn(n.name, n.a.map(() => n.pr), n.a.map((x) => ev(x).v[0]), n.a.map((x) => show(x))));
      case 'd': return cov(ev(n.x), n.ix, n.op === '\\partial');
      case 'box': { const T = ev(n.x), k = '~' + fresh++; const U = cov(T, { n: k, up: false }, false), W = cov(U, { n: k, up: true }, false); return W; }
      case 'dsq': { const T = ev(n.x); if (T.ix.length) throw new Fail('index', 'Write the square of the derivative of a tensor with its indices.'); let x = ZERO; if (geo.mat) { const d = R4.map((m) => geo.D(m, T.v[0])); for (const m of R4) for (const l of R4) if (!geo.gim[m][l].zero) x = add(x, mul(geo.gim[m][l], d[m], d[l])); return S(x); } for (const m of R4) { const d = geo.D(m, T.v[0]); x = add(x, mul(geo.gi[m], d, d)); } return S(x); }
      case 'sym': {
        const r = n.ix.length, k = kind.get(n.name + '|' + r);
        if (!r) { if (!k) throw new Fail('symbol', 'The symbol ' + n.name + ' has no meaning yet.');
          if (k.kind === 'ricci') return S(geo.scal()); if (k.kind === 'gb') return S(geo.gb()); if (k.kind === 'det') return S(geo.det); if (k.kind === 'scalar') return S(field(n.name)); if (k.kind === 'const') return S(sym(n.name));
          if (k.kind === 'kin') { if (geo.mat) { const f = field(phi), d = R4.map((m) => geo.D(m, f)); let x = ZERO; for (const m of R4) for (const l of R4) if (!geo.gim[m][l].zero) x = add(x, mul(geo.gim[m][l], d[m], d[l])); return S(mul(num(-geo.s, 2), x)); } field(phi); const d = v(phi, 1); return S(geo.sph ? mul(num(-1, 2), v('w'), d, d) : mul(HALF, d, d, pow(v('N'), num(-2)))); }
          if (k.kind === 'def') return ev(defs[n.name].ast);
          throw new Fail('symbol', 'Tell the app what ' + n.name + ' is.'); }
        if (k && k.kind === 'kron') return trace({ ix: n.ix, v: (() => { const o = []; each(2, (I) => o.push(I[0] === I[1] ? ONE : ZERO)); return o; })() });
        if (geo.mat) { let w = down(n.name, r); n.ix.forEach((i, q) => { if (i.up) w = act(w, r, q, geo.gim); }); return trace({ ix: n.ix.map((i) => ({ ...i })), v: w }); }
        const d = down(n.name, r), o = []; each(r, (I, j) => { let x = d[j]; if (!x.zero) n.ix.forEach((i, q) => { if (i.up) x = mul(x, geo.gi[I[q]]); }); o.push(x); });
        return trace({ ix: n.ix.map((i) => ({ ...i })), v: o });
      }
    }
    throw new Fail('syntax', 'This part of the action cannot be evaluated yet.');
  }
  return { ev, used, phi, vecOf };
}

/* ---------- variation ---------- */
function euler(L, q) { const n = order(L, q), parts = []; let r = ZERO; for (let k = 0; k <= n; k++) { let d = dby(L, q, k); const raw = d; for (let j = 0; j < k; j++) d = neg(dt(d)); if (!raw.zero) parts.push({ k, raw, val: d }); r = add(r, d); } return { e: r, parts, n }; }
function energy(L, qs) { // conserved quantity of the reduced system (Ostrogradsky form)
  let h = neg(L); for (const q of qs) { const n = order(L, q); for (let i = 0; i < n; i++) { let P = ZERO; for (let j = 0; i + 1 + j <= n; j++) { let d = dby(L, q, i + 1 + j); for (let m = 0; m < j; m++) d = neg(dt(d)); P = add(P, d); } h = add(h, mul(v(q, i + 1), P)); } } return h;
}
/* numerical test: change the action integral by a small variation and compare with the equation */
const GL = (() => { const n = 20, x = [], w = []; for (let i = 0; i < n; i++) { let z = Math.cos(Math.PI * (i + .75) / (n + .5)), d; for (let k = 0; k < 60; k++) { let p = 1, q = 0; for (let j = 0; j < n; j++) { const r = q; q = p; p = ((2 * j + 1) * z * q - j * r) / (j + 1); } d = n * (z * p - q) / (z * z - 1); const s = p / d; z -= s; if (Math.abs(s) < 1e-15) break; } x.push((1 - z) / 2); w.push(1 / ((1 - z * z) * d * d)); } return { x, w }; })();
const hash = (s, m) => { let h = 7 + m; for (const c of s) h = (h * 31 + c.charCodeAt(0)) % 9973; return h / 9973; };
let AMP = 1; // size of the time or radius dependence of the test functions
const trial = (q, n, t) => { const a = hash(q, 1), b = hash(q, 2), c = hash(q, 3), w = 1 + hash(q, 4), pos = ['N', 'a', 'u', 'w', '\\varrho'].includes(q) ? 1.1 : .35; const p = [pos + .3 * a + AMP * ((.35 + .3 * b) * t + .25 * c * t * t), AMP * (.35 + .3 * b + .5 * c * t), AMP * .5 * c][n] || 0; const s = AMP * .15 * Math.pow(w, n) * Math.sin(w * t + n * Math.PI / 2); return p + s; };
function envAt(t, q, eps, eta) { const memo = new Map(); return { memo, v: (a) => trial(a.q, a.n, t) + (a.q === q ? eps * eta(a.n, t) : 0), s: (n) => .8 + .7 * hash(n, 5), f: (a, x) => { let r = 1 + hash(a.name, 6), u = 0; a.d.forEach((d, i) => { const k = .11 + .1 * hash(a.name, 7 + i); u += k * x[i]; r *= Math.pow(k, d); }); return r * Math.exp(u); } }; }
function polyEta(m) { let c = [1]; for (let i = 0; i < m; i++) { const d = new Array(c.length + 2).fill(0); c.forEach((x, k) => { d[k + 1] += 4 * x; d[k + 2] -= 4 * x; }); c = d; } const ds = [c]; return (n, t) => { while (ds.length <= n) { const l = ds[ds.length - 1]; ds.push(l.slice(1).map((x, k) => x * (k + 1))); } let s = 0; const p = ds[n]; for (let k = p.length - 1; k >= 0; k--) s = s * t + p[k]; return s; }; }
function numCheck(L, q, e, n) { // smaller test functions are tried where a square root would become undefined
  try { let r; for (AMP of [1, .3, .1]) { r = numCheck1(L, q, e, n); if (r.ok) break; } return r; } finally { AMP = 1; }
}
function numCheck1(L, q, e, n) {
  const eta = polyEta(Math.max(2, n + 1)), I = (eps) => GL.x.reduce((s, t, i) => s + GL.w[i] * evalf(L, envAt(t, q, eps, eta)), 0);
  const h = 2e-3, d1 = (I(h) - I(-h)) / (2 * h), d2 = (I(2 * h) - I(-2 * h)) / (4 * h), lhs = (4 * d1 - d2) / 3;
  let rhs = 0, mag = 0; GL.x.forEach((t, i) => { const y = evalf(e, envAt(t, '', 0, eta)) * eta(0, t) * GL.w[i]; rhs += y; mag += Math.abs(y); });
  const err = Math.abs(lhs - rhs) / Math.max(mag, 1e-9); return { lhs, rhs, err, ok: err < 1e-5 || (mag < 1e-9 && Math.abs(lhs) < 1e-7) };
}
const numZero = (x) => { if (x.zero) return true; let s = 0, m = 0; for (const t of [.13, .41, .77]) { s += Math.abs(evalf(x, envAt(t, '', 0, null))); for (const u of x.t.values()) m += Math.abs(evalf(new E(new Map([['k', u]])), envAt(t, '', 0, null))); } return s < 1e-9 * Math.max(m, 1e-30); };

function defsOf(list) { const o = {}; for (const src of list || []) { if (!src.trim()) continue; const i = src.indexOf('='); if (i < 0) throw new Fail('syntax', 'A definition needs an equals sign: ' + src); const l = parse(src.slice(0, i)); if (l.t !== 'sym') throw new Fail('syntax', 'The left side of a definition must be one new symbol.'); o[l.name] = { rank: l.ix.length, ix: l.ix, ast: parse(src.slice(i + 1)), src }; } return o; }
function derive(o) { // o: { tex, bg, s, c, defs, over, limit }
  deadline = Date.now() + (o.limit || 20000); const t0 = Date.now();
  try {
    const ast = parse(o.tex), defs = defsOf(o.defs), syms = symbols(ast, defs, o.over || {}, o.bg), geo = geometry(o.bg, o.s, o.c);
    const open = syms.filter((x) => x.kind === 'ask' || x.kind === 'bad'); if (open.length) throw new Fail('symbol', 'Tell the app what ' + open.map((x) => x.name).join(', ') + ' means.');
    const ctx = evaluator(geo, syms, defs), T = ctx.ev(ast); if (T.ix.length) throw new Fail('index', 'The action has a free index: ' + T.ix.map((i) => nm(i.n)).join(', ') + '. Every index must be summed.');
    let L = T.v[0]; if (geo.sph && !L.zero) { L = mul(L, A(SIN, NEG)); walk(L, (a) => { if (a.t === 'ang') throw new Fail('angle', hasDet(ast) ? 'The action still depends on the angle θ, because it uses g in another way than √−g. Its symmetry is reduced, and spherical coordinates are not allowed for it without a compensating Jacobian.' : 'The action has no √−g, so it still depends on the angle θ.'); }); }
    const qs = [...geo.vars, ...ctx.used].filter((q, i, l) => l.indexOf(q) === i), out = [];
    if (L.zero) throw new Fail('empty', 'The action vanishes on this background, so it gives no equations here.');
    for (const q of qs) { const r = euler(L, q), chkd = numCheck(L, q, r.e, r.n); out.push({ q, ...r, check: chkd, zero: numZero(r.e), absent: r.n < 0 }); }
    const E0 = (q) => out.find((x) => x.q === q).e; let K = energy(L, qs); for (const q of qs) if (geo.sph ? /_r$/.test(q) : q === 'N' || /_0$/.test(q)) K = add(K, mul(v(q), E0(q)));
    if (geo.sph) K = add(K, mul(num(-2), v('w'), E0('w'))); // 1/sqrt(w) plays the part of a lapse along r
    const inv = numZero(K); const mx = Math.max(...qs.map((q) => order(L, q))); let vac = null;
    out.forEach((x) => { const h = Math.max(...qs.map((q) => order(x.e, q))); x.hi = h; }); const top = Math.max(...out.map((x) => x.hi)); out.forEach((x) => { x.constraint = !x.zero && (x.n === 0 || (inv && x.q === (geo.sph ? 'w' : 'N'))); });
    out.forEach((x) => { const y = tidy(x.e); x.impossible = !x.zero && y.single && [...y.t.values()][0].f.every(([a]) => a.t === 'sym' || a.t === 'num'); });
    const comb = {}; if (o.bg === 'bianchi') { const p = E0('\\beta_1'), q = E0('\\beta_2'); comb['\\beta_1'] = scale(sub(scale(p, Q(2)), q), Q(1, 3)); comb['\\beta_2'] = scale(sub(scale(q, Q(2)), p), Q(1, 3)); }
    return { ok: true, ast, syms, geo, L, qs, eqs: out, comb, K, inv, vectors_: 0, higher: mx > 2 || (top > 2), R: geo.scal(), GB: syms.some((x) => x.kind === 'gb') ? geo.gb() : null, vectors: syms.filter((x) => x.kind === 'vector' || x.kind === 'fs').length, phi: ctx.phi, ms: Date.now() - t0 };
  } finally { deadline = Infinity; }
}

/* ---------- presenting results ---------- */
const POSV = new Set(['N', 'a', 'u', 'w', '\\varrho', 'r']);
let PRIME = false; // static backgrounds: derivatives are written as primes
function tidy(x) { // remove a common factor that cannot vanish (numbers, powers of N and a, exponentials, constants)
  if (x.zero) return x; const c = content(x), f = c.f.filter(([a]) => (a.t === 'var' && a.n === 0 && POSV.has(a.q)) || a.t === 'exp' || a.t === 'num'); let y = mul(x, invMono(c.c, f)); return y;
}
function hubble(x) { // a-dot = a H, and so on
  const P = [ONE], up = (n) => { while (P.length <= n) P.push(add(dt(P[P.length - 1]), mul(v('H'), P[P.length - 1]))); return P[n]; };
  return subst(x, (a) => a.t === 'var' && a.q === 'a' && a.n > 0 ? mul(v('a'), up(a.n)) : null);
}
const unitN_ = (x) => subst(x, (a) => a.t === 'var' && a.q === 'N' ? (a.n ? ZERO : ONE) : null);
const deco = (q, n) => { const m = q.match(/^(\\[A-Za-z]+|[A-Za-z]|\\[a-z]+\{[^}]*\})(.*)$/), b = m ? m[1] : q, r = m ? m[2] : ''; if (PRIME && n) return b + r + (n < 4 ? "^{" + '\\prime'.repeat(n) + '}' : '^{(' + n + ')}'); return (n === 0 ? b : n < 4 ? ['', '\\dot', '\\ddot', '\\dddot'][n] + '{' + b + '}' : b + '^{(' + n + ')}') + r; };
const areal = (x) => subst(x, (a) => a.t === 'var' && a.q === '\\varrho' ? (a.n === 0 ? v('r') : a.n === 1 ? ONE : ZERO) : null);
const rank = (a) => a.t === 'num' ? 0 : a.t === 'sym' ? 1 : a.t === 'fun' ? 2 : a.t === 'bf' ? 3 : a.t === 'sum' ? 4 : a.t === 'var' || a.t === 'cat' ? 5 : 6;
function texAtom(a, e) { // atom to a positive or symbolic power
  const n = isNum(e), one = n && n.n === 1n && n.d === 1n, half = n && n.n === 1n && n.d === 2n; let s, br = false;
  if (a.t === 'exp') return 'e^{' + tex(e) + '}';
  if (a.t === 'num') s = '' + a.v; else if (a.t === 'sym') { s = a.n; br = /\^/.test(s); } else if (a.t === 'var') { s = deco(a.q, a.n); br = /\^/.test(s); if (PRIME && a.n && a.n < 4 && isInt(n) && n.n > 1n) return s.replace(/\}$/, '\\,' + n.n + '}'); }
  else if (a.t === 'fun') { const m = a.d.reduce((p, q) => p + q, 0), ar = a.lab.join(','); s = a.a.length === 1 ? a.name + (m < 4 ? "'".repeat(m) : '^{(' + m + ')}') : (m ? '\\partial_{' + a.d.map((k, i) => a.lab[i].repeat(k)).join('') + '}' : '') + a.name; const arg = a.a.length === 1 && a.lab[0].length > 0 ? '' : ''; if (one) return s + (a.name === 'P' || a.a.length > 1 || m === 0 ? '(' + ar + ')' : '(' + ar + ')') + arg; br = m > 0; s = br ? s + '(' + ar + ')' : null; if (!br) return a.name + '(' + ar + ')^{' + tex(e) + '}'; }
  else if (a.t === 'cat') { if (a.pw && !one) return a.pw(tex(e)); s = a.tex; br = !a.def && (a.br || /\^|\\partial|'/.test(s)); }
  else if (a.t === 'bf') s = '\\' + a.name + '\\left(' + tex(a.a[0]) + '\\right)'; else { s = tex(a.x); if (half) return '\\sqrt{' + s + '}'; return '\\left(' + s + '\\right)' + (one ? '' : '^{' + tex(e) + '}'); }
  if (one) return s; if (half) return '\\sqrt{' + s + '}'; return (br || a.t === 'bf' ? '\\left(' + s + '\\right)' : s) + '^{' + tex(e) + '}';
}
const sortF = (f) => f.slice().sort((p, q) => rank(p[0]) - rank(q[0]) || (p[0].t === 'var' ? (p[0].n - q[0].n) || cmp(p[0], q[0]) : cmp(p[0], q[0])));
function texMono(c, f, inner) { // sign is handled by the caller
  if (CTX && !inner && f.length > 1) { const bare = (a, e) => (a.t === 'sum' ? tex(a.x) : a.def && !a.nmd ? tex(a.def) : null), pos = f.filter(([, e]) => !(isNum(e) && isNum(e).n < 0n)), low = f.filter(([a, e]) => a.t !== 'exp' && isNum(e) && isNum(e).n < 0n), one = (l, k) => l.length === 1 && isNum(l[0][1]) && isNum(l[0][1]).d === 1n && isNum(l[0][1]).n === k ? bare(l[0][0]) : null; const N = c.n < 0n ? -c.n : c.n, u = N === 1n ? one(pos, 1n) : null, d = c.d === 1n ? one(low, -1n) : null; if ((u || d) && low.length) { const g = (l, k, s) => (k !== 1n || !l.length ? k + (l.length ? '\\,' : '') : '') + sortF(l).map(([a, e]) => texAtom(a, s ? neg(e) : e)).join('\\,'); return '\\frac{' + (u || g(pos, N, false)) + '}{' + (d || g(low, c.d, true)) + '}'; } }
  const up = [], dn = []; for (const [a, e] of sortF(f)) { const n = isNum(e); if (n && n.n < 0n && a.t !== 'exp') dn.push(texAtom(a, neg(e))); else up.push(texAtom(a, e)); }
  const n = c.n < 0n ? -c.n : c.n; if (inner) up.push(inner);
  if (!dn.length) { const r = c.d === 1n ? (n === 1n && up.length ? '' : '' + n) : '\\tfrac{' + n + '}{' + c.d + '}'; return r + (r && up.length ? '\\,' : '') + up.join('\\,'); }
  if (inner && up.length > 1 || inner) { up.pop(); return '\\frac{' + ((n !== 1n || !up.length ? '' + n : '') + up.join('\\,')) + '}{' + ((c.d !== 1n ? c.d + '\\,' : '') + dn.join('\\,')) + '}' + inner; }
  return '\\frac{' + ((n !== 1n || !up.length ? '' + n : '') + (n !== 1n && up.length ? '\\,' : '') + up.join('\\,')) + '}{' + ((c.d !== 1n ? c.d + '\\,' : '') + dn.join('\\,')) + '}';
}
const weight = (m) => { let s = 0; for (const [a, e] of m.f) if (a.t === 'var') s += a.n * 10 + (isNum(e) ? 0 : 1); else if (a.m) s += 1 + 10 * a.m.reduce((p, q) => p + q, 0); return s; };
function texSum(ms) { return ms.map((m, i) => (m.c.n < 0n ? '-' : i ? '+' : '') + texMono(m.c, m.f)).join(''); }
const tex = (x) => { if (x.zero) return '0'; const ms = [...x.t.values()].sort((p, q) => weight(q) - weight(p) || q.f.length - p.f.length); const i = ms.findIndex((m) => m.c.n > 0n); if (i > 0) ms.unshift(ms.splice(i, 1)[0]); return texSum(ms); };
function texGroup(x) { // collect terms that share constants and free functions
  if (x.zero) return '0'; const G = new Map(), C = new Map(), lead = [];
  for (const m of x.t.values()) { // terms that differ only in a polynomial of constants, next to a symbolic power or a free function
    const a = m.f.filter(([p, e]) => p.t === 'sym' && isNum(e) && isNum(e).n > 0n), b = m.f.filter((p) => !a.includes(p)); if (!b.some(([p, e]) => isNum(e) === null && p.t !== 'exp')) continue;
    const k = fkey(b); if (!C.has(k)) C.set(k, { b, ms: [] }); C.get(k).ms.push([m, { c: m.c, f: a }]); }
  for (const { b, ms } of C.values()) if (ms.length > 1) { let y = new E(new Map(ms.map(([, m]) => [fkey(m.f), m]))); const c = content(y); y = mul(y, invMono(c.c, c.f)); let sg = 1; if (/^-/.test(tex(y))) { y = neg(y); sg = -1; } lead.push((sg < 0 ? '-' : '+') + texMono(c.c, c.f, '\\left(' + tex(y) + '\\right)') + '\\,' + texMono(Q1, b)); const t = new Map(x.t); ms.forEach(([m]) => t.delete(fkey(m.f))); x = new E(t); }
  if (x.zero) return lead.join('').replace(/^\+/, '');
  for (const m of x.t.values()) { const o = [], i = []; for (const p of m.f) ((p[0].t === 'var' || p[0].t === 'cat') && isNum(p[1]) || p[0].t === 'exp' ? i : o).push(p); const k = fkey(o); if (!G.has(k)) G.set(k, { o, ms: [], w: 0 }); const g = G.get(k); g.ms.push({ c: m.c, f: i }); g.w = Math.max(g.w, weight({ f: i })); }
  const L = [...G.values()].sort((p, q) => q.o.some(([a]) => a.t === 'fun' && a.d.some((d) => d > 1)) - p.o.some(([a]) => a.t === 'fun' && a.d.some((d) => d > 1)) || q.ms.length - p.ms.length || q.w - p.w);
  return (L.map((g, i) => {
    if (g.ms.length === 1) { const m = g.ms[0]; return (m.c.n < 0n ? '-' : i ? '+' : '') + texMono(m.c, [...g.o, ...m.f].sort((a, b) => cmp(a[0], b[0]))); }
    let y = new E(new Map(g.ms.map((m) => [fkey(m.f), m]))); const c = content(y), whole = !g.o.length && L.length === 1; y = mul(y, invMono(c.c, c.f)); const ms = [...y.t.values()].sort((p, q) => weight(q) - weight(p)); let s = 1; if (ms[0].c.n < 0n) { s = -1; y = neg(y); }
    const body = tex(y); if (whole && !c.f.length && c.c.n === 1n && c.c.d === 1n) return (s < 0 ? '' : '') + body;
    if (!g.o.length && !c.f.length && qs(c.c) === '1') return (s < 0 ? '-\\left(' + body + '\\right)' : (i ? '+' : '') + (i ? body.replace(/^/, '') : body));
    return (s < 0 ? '-' : i ? '+' : '') + texMono(c.c, [...g.o, ...c.f].sort((a, b) => cmp(a[0], b[0])), '\\left(' + body + '\\right)');
  }).join('') + lead.join(''));
}
/* ---------- known static spherical spacetimes (Mueller & Grave, Catalogue of Spacetimes, 2010) ---------- */
const LIB = (() => {
  const r = v('r'), i = (n) => pow(r, num(-n)), rs = sym('r_s'), one = (...x) => add(ONE, ...x), ql = sym('\\Lambda_{*}'), q2 = sym('\\rho Q^2'), q = sym('q');
  const S = neg(mul(rs, i(1))), Lm = mul(num(-1, 3), ql, r, r), RN = mul(q2, i(2)), f = (x, o = {}) => ({ u: x, w: x, y: r, ...o });
  return { mink: ['Minkowski', '2.1.3', f(ONE)], schw: ['Schwarzschild', '2.2.1', f(one(S))], rn: ['Reissner–Nordström', '2.20', f(one(S, RN), { A: mul(q, i(1)) })], kott: ['Kottler (Schwarzschild–de Sitter)', '2.15', f(one(S, Lm))], ds: ['de Sitter, static', '2.21.4', f(one(Lm))], mono: ['Barriola–Vilenkin monopole', '2.4', { u: ONE, w: ONE, y: mul(sym('k'), r) }], worm: ['Morris–Thorne wormhole', '2.16', { u: ONE, w: ONE, y: pow(add(powInt(sym('b_0'), 2), mul(r, r)), HALF) }] };
})();
function plug(x, m) { // insert a known solution; every other field is constant, apart from the electric potential
  const memo = new Map(), at = (q, n) => { const k = q + n; if (!memo.has(k)) memo.set(k, n === 0 ? (q === 'u' ? m.u : q === 'w' ? m.w : q === '\\varrho' ? m.y : /_0$/.test(q) ? m.A || ZERO : /_r$/.test(q) ? ZERO : sym(/_/.test(q) ? q.replace(/_\{?([^}]*)\}?$/, '_{$1*}') : q + '_{*}')) : dt(at(q, n - 1))); return memo.get(k); };
  return subst(x, (a) => a.t === 'var' && a.q !== 'r' ? at(a.q, a.n) : null, ratio);
}
function clear(x) { // remove negative powers of sums, so that cancellations become visible
  for (let g = 0; g < 6; g++) { const lo = new Map(); for (const m of x.t.values()) for (const [a, e] of m.f) if (a.t === 'sum') { const n = isNum(e); if (n && (!lo.has(a) || qnum(n) < qnum(lo.get(a)))) lo.set(a, n); }
    let f = ONE; for (const [a, n] of lo) { const all = [...x.t.values()].every((m) => m.f.some(([b]) => b === a)); if (n.n < 0n || all) f = mul(f, A(a, mono(Q(-n.n, n.d), []))); } if (f === ONE) break; x = mul(x, f); }
  return x;
}
const inR = (x) => { const o = new Map(); for (const m of x.t.values()) { const i = m.f.findIndex(([a]) => a.t === 'var' && a.q === 'r'), n = i < 0 ? Q0 : isNum(m.f[i][1]); if (!n || n.d !== 1n) return null; const k = Number(n.n); o.set(k, add(o.get(k) || ZERO, mono(m.c, m.f.filter((_, j) => j !== i)))); } for (const [k, c] of o) if (c.zero) o.delete(k); return o; };
function exactDiv(P, B) { // polynomial division in r; null when there is a remainder
  const b = inR(B); if (!b || !b.size) return null; const db = Math.max(...b.keys()), lb = b.get(db); if (!lb.single) return null; const il = pow(lb, NEG); let q = ZERO, p = inR(P); if (!p) return null; const low = Math.min(...p.keys()) - Math.min(...b.keys());
  for (let g = 0; g < 60 && !P.zero; g++) { p = inR(P); const d = Math.max(...p.keys()); if (d - db < low) return null; const t = mul(p.get(d), il, pow(v('r'), num(d - db))); q = add(q, t); P = sub(P, mul(t, B)); } return P.zero ? q : null;
}
function ratio(x) { // put over a common denominator and cancel
  const S = new Set(); for (const m of x.t.values()) for (const [a, e] of m.f) if (a.t === 'sum' && isInt(isNum(e))) S.add(a);
  for (const a of S) { let k = 0; for (const m of x.t.values()) { const p = m.f.find(([b]) => b === a); if (p) k = Math.min(k, Number(isNum(p[1]).n)); } if (!k) continue; let P = mul(x, A(a, num(-k))); if (P.zero) return ZERO; while (k < 0) { const d = exactDiv(P, a.x); if (!d) break; P = d; k++; } x = k ? mul(P, A(a, num(k))) : P; }
  return x;
}
function curvature(m) { const geo = geometry('sph', 1, 1), p = (x) => plug(x, m); let k = ZERO; const Rm = geo.riem(); for (let a = 0; a < 4; a++) for (let b = 0; b < 4; b++) for (let c = 0; c < 4; c++) for (let d = 0; d < 4; d++) { const y = Rm[a][b][c][d]; if (!y.zero) k = add(k, mul(geo.g[a], geo.gi[b], geo.gi[c], geo.gi[d], y, y)); } return { geo, p, R: p(geo.scal()), K: p(k) }; }
const NONZERO = /^(M|m_\{?P|\\kappa|G$|r_s|\\Lambda_\{\*\}|\\rho Q\^2|k$|b_0)/; // scales that are not zero by assumption
function knownCheck(r, key) {
  const [name, sec, m] = LIB[key]; let cond = [], fail = false, open = false;
  const put = (c) => { c = mul(c, invMono(Q1, content(c).f.filter(([a]) => a.t === 'sym' && NONZERO.test(a.n)))); const k = content(c); c = mul(c, invMono(k.c, []));
    if (isNum(c)) { fail = true; return; } if (c.single) c = mono(Q1, [...c.t.values()][0].f.map(([a, e]) => { const n = isNum(e); return [a, n && n.n > 0n && a.t !== 'exp' ? ONE : e]; })); if (/^-/.test(tex(c))) c = neg(c); if (!cond.some((d) => d.key === c.key || d.key === neg(c).key)) cond.push(c); };
  const hasR = (z) => { let h = false; walk(z, (b) => { if (b.t === 'var') h = true; }); return h; };
  for (const e of r.eqs) { const y = clear(plug(e.e, m)); if (y.zero || numZero(y)) continue; const by = new Map(); let bad = false;
    for (const t of y.t.values()) { const i = t.f.findIndex(([a]) => a.t === 'var' && a.q === 'r'), p = i < 0 ? '0' : t.f[i][1].key, rest = t.f.filter((_, j) => j !== i); if (rest.some(([a]) => a.t === 'sum' || ((a.t === 'fun' || a.t === 'bf') && a.a.some(hasR)))) bad = true; by.set(p, add(by.get(p) || ZERO, mono(t.c, rest))); }
    if (bad) { open = true; continue; } for (const c of by.values()) if (!c.zero) put(c); }
  for (let g = 0; g < 4 && !fail; g++) { // a condition X = 0 simplifies the others
    const z = new Set(cond.filter((c) => c.single && [...c.t.values()][0].f.length === 1).map((c) => [...c.t.values()][0].f[0][0])); if (!z.size) break; const old = cond, keep = old.filter((c) => c.single && [...c.t.values()][0].f.length === 1); cond = keep.slice();
    for (const c of old) if (!keep.includes(c)) { let d = ZERO; for (const m of c.t.values()) if (!m.f.some(([b]) => z.has(b))) d = add(d, mono(m.c, m.f)); if (!d.zero) put(d); } if (cond.length === old.length && cond.every((c) => old.some((d) => d.key === c.key))) break; }
  cond = cond.filter((c) => !(c.single && cond.some((d) => d !== c && d.single && [...d.t.values()][0].f.every(([a]) => [...c.t.values()][0].f.some(([b]) => a === b)))));
  const cv = curvature(m), sh = (x) => { const y = ratio(x); return numZero(y) ? '0' : texGroup(y); };
  return { key, name, sec, u: tex(m.u), w: tex(m.w), y: tex(powInt(m.y, 2)), A: m.A && r.vectors ? tex(m.A) : '', fields: r.qs.filter((q) => !['u', 'w', '\\varrho'].includes(q) && !/_[0r]$/.test(q)), status: fail || open ? 'no' : cond.length ? 'if' : 'yes', open, cond: cond.sort((a, b) => a.t.size - b.t.size).slice(0, 6).map(tex), R: sh(cv.R), K: sh(cv.K) };
}
/* ---------- catalogue of metrics (Mueller & Grave, Catalogue of Spacetimes, 2010) ----------
   Coordinates and functions of them are 'cat' atoms: d(i) is the derivative along coordinate i, sq() the
   value of the square where it is known (cos^2, cosh^2), val a number for numerical tests. */
const SMP = [.23, .41, .37, .59], valS = (n) => .8 + .7 * hash(n, 5);
const CT = (key, tx, o) => A(atom({ t: 'cat', k: 'c:' + key, tex: tx, kind: 'x', ...o }));
function kit(id) {
  const X = (i, tx, val, o = {}) => { const e = CT(id + ':0' + tx, tx, { d: (j) => i === j ? ONE : ZERO, val: (k) => val + .13 * SMP[k], co: i, ...o }); return e; };
  const pair = (i, x, n1, n2, sg, rate, tx, f1, f2) => { let S, C; const nv = (k) => evalf(mul(x, rate), catEnv(k)); // sin, cos (sg = -1) or sinh, cosh (sg = 1) of rate * x
    S = CT(id + ':1' + n1 + tx, '\\' + n1 + ' ' + tx, { ci: i, cv: (k) => evalf(x, catEnv(k)), d: (j) => i === j ? mul(rate, C) : ZERO, val: (k) => f1(nv(k)), alt: sg < 0 ? () => CT(id + ':2' + n2 + tx + '~', '\\' + n2 + ' ' + tx, { d: () => ZERO, val: (k) => f2(nv(k)), pw: (e) => '\\' + n2 + '^{' + e + '}' + tx }) : null, pw: (e) => '\\' + n1 + '^{' + e + '}' + tx });
    C = CT(id + ':2' + n2 + tx, '\\' + n2 + ' ' + tx, { d: (j) => i === j ? mul(num(sg), rate, S) : ZERO, val: (k) => f2(nv(k)), pw: (e) => '\\' + n2 + '^{' + e + '}' + tx, sq: () => add(ONE, mul(num(sg), S, S)) }); return [S, C]; };
  const trig = (i, x, tx, rate = ONE) => pair(i, x, 'sin', 'cos', -1, rate, tx, Math.sin, Math.cos), hyp = (i, x, tx, rate = ONE) => pair(i, x, 'sinh', 'cosh', 1, rate, tx, Math.sinh, Math.cosh);
  const F = (nmz, du, dot, val = 1.2) => { const g = (n) => CT(id + ':f' + nmz + n, n === 0 ? nmz : dot ? ['', '\\dot ', '\\ddot ', '\\dddot '][n] ? ['', '\\dot ', '\\ddot ', '\\dddot '][n] + nmz : nmz + '^{(' + n + ')}' : nmz + (n < 4 ? "'".repeat(n) : '^{(' + n + ')}'), { kind: 'fun', br: n > 0, d: (j) => du[j] ? mul(num(du[j]), g(n + 1)) : ZERO, val: (k) => (n ? .3 : val) + .5 * hash(id + nmz + n, k + 1) }); return g(0); };
  const N = (tag, x, nmz) => CT(id + ':9' + tag, nmz || '\\left(' + tex(x) + '\\right)', { def: x, nmd: !!nmz, pw: (e) => (nmz || '\\left(' + tex(x) + '\\right)') + '^{' + e + '}', d: (j) => DX(j, x), val: (k) => evalf(x, catEnv(k)) }); // a named sum, multiplied out only when terms are compared
  return { X, trig, hyp, F, N };
}
const catEnv = (k) => ({ memo: new Map(), v: (a) => .5 + hash(a.q, 3), s: valS, cv: (a) => a.val(k), f: (a, x) => { let r = 1 + hash(a.name, 6), u = 0; a.d.forEach((d, i) => { const w = .11 + .1 * hash(a.name, 7 + i); u += w * x[i]; r *= Math.pow(w, d); }); return r * Math.exp(u); } });
const CAT = (() => {
  const L = {}, sq = (x) => mul(x, x), inv = (x) => pow(x, NEG), P = (n) => sym(n), rs = P('r_s'), T2 = '\\vartheta', PH = '\\varphi';
  const put = (key, group, name, sec, f, note = '') => { let c = null; L[key] = { key, group, name, sec, note, get: () => { if (c) return c; NORM = false; const t = f(kit(key)).g; NORM = key !== 'jnw'; c = f(kit(key)); c.raw = t; if (c.m) c.g = I4.map((i) => c.m['' + i + i] || ZERO); c.norm = NORM; NORM = false; return c; } }; };
  const sphere = (K) => { const th = K.X(2, T2, 1); return K.trig(2, th, T2); };
  const ang = (K, y2, x = 0) => { const [S] = sphere(K); return [y2, mul(y2, S, S)]; };
  const stat = (key, group, name, sec, u, w, y2, o = {}) => put(key, group, name, sec, (K) => { const r = K.X(1, 'r', o.r || 6), y = y2 ? y2(r) : sq(r); return { x: ['t', 'r', T2, PH], tx: o.tx, g: [u(r), inv(w(r)), ...ang(K, y)], A: o.A ? { 0: o.A(r) } : null }; }, o.note);
  const M = 'Flat spacetime', B = 'Black holes', C = 'Cosmology', W = 'Waves', D = 'Levi-Civita type D', O = 'Other';
  const one = () => ONE, sch = (r) => sub(ONE, div(rs, r)), LS = P('\\Lambda_{*}'), al = P('\\alpha_{*}');
  put('mcar', M, 'Minkowski, Cartesian', '2.1.1', () => ({ x: ['t', 'x', 'y', 'z'], g: [ONE, ONE, ONE, ONE] }));
  put('mcyl', M, 'Minkowski, cylindrical', '2.1.2', (K) => ({ x: ['t', 'r', PH, 'z'], g: [ONE, ONE, sq(K.X(1, 'r', 2)), ONE] }));
  stat('msph', M, 'Minkowski, spherical', '2.1.3', one, one);
  put('rind', M, 'Rindler', '2.1.6', (K) => { const r = K.X(1, '\\rho', 2); return { x: ['\\tau', '\\rho', 'y', 'z'], g: [pow(r, num(-2)), pow(r, num(-4)), ONE, ONE] }; });
  stat('schw', B, 'Schwarzschild', '2.2.1', sch, sch);
  put('siso', B, 'Schwarzschild, isotropic', '2.2.3', (K) => { const r = K.X(1, '\\rho', 6), q = div(P('\\rho_s'), r), h = K.N('p', add(ONE, q)), f = powInt(h, 4); return { x: ['t', '\\rho', T2, PH], g: [mul(sq(K.N('m', sub(ONE, q))), pow(h, num(-2))), f, ...ang(K, mul(f, r, r))] }; }, 'Here ρ_s = r_s/4.');
  const impl = (key, i, dr, val) => { const r = CT(key + ':3r', 'r', { d: (j) => dr(r)[j] || ZERO, val }); return r; };
  put('krus', B, 'Schwarzschild, Kruskal–Szekeres', '2.2.5', (K) => { const T = K.X(0, 'T', .4), er = (r, n) => exp(mul(num(n), r, inv(rs))); let Z; const r = impl('krus', 0, (q) => { const f = mul(num(2), rs, rs, er(q, -1), inv(q)); return [neg(mul(f, T)), mul(f, Z)]; }, (k) => 3 + SMP[k]);
    Z = K.X(1, '\\bar X', 1, { sq: () => add(sq(T), mul(sub(div(r, rs), ONE), er(r, 1))), val: (k) => { const q = 3 + SMP[k], a = valS('r_s'), t = .4 + .13 * SMP[k]; return Math.sqrt(t * t + (q / a - 1) * Math.exp(q / a)); } }); const f = mul(num(4), powInt(rs, 3), inv(r), er(r, -1)); return { x: ['T', '\\bar X', T2, PH], g: [f, f, ...ang(K, sq(r))] }; }, 'r is defined by (r/r_s − 1) exp(r/r_s) = X̄² − T². The catalogue writes X for X̄.');
  put('tort', B, 'Schwarzschild, tortoise', '2.2.6', (K) => { const r = impl('tort', 1, (q) => [ZERO, sch(q)], (k) => 5 + SMP[k]); return { x: ['t', '\\rho', T2, PH], g: [sch(r), sch(r), ...ang(K, sq(r))] }; }, 'r(ρ) is defined by ρ = r + r_s ln(r/r_s − 1).');
  put('stri', B, 'Cosmic string in Schwarzschild', '2.7', (K) => { const r = K.X(1, 'r', 6), [a, b] = ang(K, sq(r)); return { x: ['t', 'r', T2, PH], g: [sch(r), inv(sch(r)), a, mul(sq(P('\\beta_{*}')), b)] }; });
  put('erns', B, 'Ernst (black hole in a magnetic field)', '2.8', (K) => { const r = K.X(1, 'r', 6), [S] = sphere(K), f = sub(ONE, div(mul(num(2), P('M_{*}')), r)), H = K.N('H', add(ONE, mul(sq(P('B_{*}')), r, r, S, S))); return { x: ['t', 'r', T2, PH], g: [mul(H, H, f), mul(H, H, inv(f)), mul(H, H, r, r), mul(r, r, S, S, pow(H, num(-2)))] }; }, 'The source is a magnetic field, so it does not solve the vacuum equations.');
  stat('kott', B, 'Kottler (Schwarzschild–de Sitter)', '2.15', (r) => sub(sch(r), mul(num(1, 3), LS, r, r)), (r) => sub(sch(r), mul(num(1, 3), LS, r, r)), null, { r: 1.7, tx: { 1: '=\\frac{\\mathrm dr^2}{1-r_s/r-\\Lambda_{*}r^2/3}' } });
  stat('rn', B, 'Reissner–Nordström', '2.20', (r) => add(sch(r), div(P('\\rho Q^2'), sq(r))), (r) => add(sch(r), div(P('\\rho Q^2'), sq(r))), null, { A: (r) => div(P('q'), r) });
  put('jnw', B, 'Janis–Newman–Winicour', '2.12', (K) => { const r = K.X(1, 'r', 6), g = P('\\gamma_{*}'), a = sub(ONE, div(rs, mul(g, r))); return { x: ['t', 'r', T2, PH], g: [pow(a, g), pow(a, neg(g)), ...ang(K, mul(r, r, pow(a, sub(ONE, g))))] }; }, 'The source is a scalar field, so it does not solve the vacuum equations unless γ∗ = 1.');
  const frw = (key, nm_, sec, f) => put(key, C, nm_, sec, (K) => { const a = K.F('a', [1], true); const { x, h } = f(K); return { x: ['t', ...x], g: [ONE, ...h.map((y) => mul(a, a, y))], own: ['a'] }; }, 'The scale factor a(t) is free. The catalogue calls it R(t).');
  const kk = P('k_{*}');
  frw('frw1', 'Friedmann–Robertson–Walker, form 1', '2.9.1', (K) => { const r = K.X(1, '\\eta', .4); return { x: ['\\eta', T2, PH], h: [inv(sub(ONE, mul(kk, r, r))), ...ang(K, sq(r))] }; });
  frw('frw2', 'Friedmann–Robertson–Walker, form 2', '2.9.2', (K) => { const r = K.X(1, 'r', .4), f = pow(add(ONE, mul(num(1, 4), kk, r, r)), num(-2)); return { x: ['r', T2, PH], h: [f, ...ang(K, mul(f, r, r))] }; });
  frw('frwc', 'Friedmann–Robertson–Walker, closed', '2.9.3', (K) => { const [S] = K.trig(1, K.X(1, '\\psi', .7), '\\psi'); return { x: ['\\psi', T2, PH], h: [ONE, ...ang(K, sq(S))] }; });
  frw('frwf', 'Friedmann–Robertson–Walker, flat', '2.9.3', (K) => ({ x: ['\\psi', T2, PH], h: [ONE, ...ang(K, sq(K.X(1, '\\psi', .7)))] }));
  frw('frwo', 'Friedmann–Robertson–Walker, open', '2.9.3', (K) => { const [S] = K.hyp(1, K.X(1, '\\psi', .7), '\\psi'); return { x: ['\\psi', T2, PH], h: [ONE, ...ang(K, sq(S))] }; });
  put('kasn', C, 'Kasner', '2.13', (K) => { const t = K.X(0, 't', 1.4); return { x: ['t', 'x', 'y', 'z'], g: [ONE, ...[1, 2, 3].map((i) => pow(t, mul(num(2), P('p_' + i))))] }; }, 'The vacuum solution has p₁ + p₂ + p₃ = 1 and p₁² + p₂² + p₃² = 1.');
  put('beka', C, 'Bertotti–Kasner', '2.5', (K) => { const t = K.X(0, 't', .4); return { x: ['t', 'r', T2, PH], g: [ONE, exp(mul(num(2), sqrt(LS), t)), ...ang(K, inv(LS))] }; });
  put('oso', C, 'Oppenheimer–Snyder, outside', '2.17.1', (K) => { const t = K.X(0, '\\tau', .4), R = K.X(1, '\\bar R', 5), f = sub(pow(R, num(3, 2)), mul(num(3, 2), sqrt(rs), t)); return { x: ['\\tau', '\\bar R', T2, PH], tx: { 1: '=\\bar R\\left(\\bar R^{3/2}-\\tfrac32\\sqrt{r_s}\\,\\tau\\right)^{-2/3}\\mathrm d\\bar R^2', 2: '\\left(\\bar R^{3/2}-\\tfrac32\\sqrt{r_s}\\,\\tau\\right)^{4/3}' }, g: [ONE, mul(R, pow(f, num(-2, 3))), ...ang(K, pow(f, num(4, 3)))] }; }, 'The catalogue writes R for R̄.');
  put('osi', C, 'Oppenheimer–Snyder, inside', '2.17.2', (K) => { const t = K.X(0, '\\tau', .3), R = K.X(1, '\\bar R', 2), f = pow(sub(ONE, mul(num(3, 2), sqrt(rs), pow(P('R_b'), num(-3, 2)), t)), num(4, 3)); return { x: ['\\tau', '\\bar R', T2, PH], tx: { 1: '\\left(1-\\tfrac32\\sqrt{r_s}\\,R_b^{-3/2}\\tau\\right)^{4/3}\\,', 2: '\\left(1-\\tfrac32\\sqrt{r_s}\\,R_b^{-3/2}\\tau\\right)^{4/3}\\bar R^2\\,' }, g: [ONE, f, ...ang(K, mul(f, R, R))] }; }, 'The inside is filled with dust. The catalogue writes R for R̄.');
  put('dss', C, 'de Sitter, global', '2.21.1', (K) => { const t = K.X(0, '\\tau', .4), [, H] = K.hyp(0, t, '(\\tau/\\alpha_{*})', inv(al)), [S] = K.trig(1, K.X(1, '\\chi', .7), '\\chi'), f = mul(al, al, H, H); return { x: ['\\tau', '\\chi', T2, PH], tx: { 1: '\\alpha_{*}^2\\cosh^2(\\tau/\\alpha_{*})\\,', 2: '\\alpha_{*}^2\\cosh^2(\\tau/\\alpha_{*})\\,\\sin^2\\chi\\,' }, g: [ONE, f, ...ang(K, mul(f, S, S))] }; });
  put('dsce', C, 'de Sitter, conformal to Einstein', '2.21.2', (K) => { const [E1] = K.trig(0, K.X(0, '\\eta', .9), '\\eta'), [S] = K.trig(1, K.X(1, '\\chi', .7), '\\chi'), f = mul(al, al, pow(E1, num(-2))); return { x: ['\\eta', '\\chi', T2, PH], g: [f, f, ...ang(K, mul(f, S, S))] }; });
  put('dscf', C, 'de Sitter, conformally flat', '2.21.3', (K) => { const t = K.X(0, 'T', .9), r = K.X(1, 'r', .5), f = mul(al, al, pow(t, num(-2))); return { x: ['T', 'r', T2, PH], g: [f, f, ...ang(K, mul(f, r, r))] }; });
  stat('dsst', C, 'de Sitter, static', '2.21.4', (r) => sub(ONE, div(sq(r), sq(al))), (r) => sub(ONE, div(sq(r), sq(al))), null, { r: .4 });
  put('dslr', C, 'de Sitter, Lemaître–Robertson', '2.21.5', (K) => { const f = exp(mul(num(2), P('H_{*}'), K.X(0, 't', .4))), r = K.X(1, 'r', 2); return { x: ['t', 'r', T2, PH], g: [ONE, f, ...ang(K, mul(f, r, r))] }; });
  put('dsca', C, 'de Sitter, Cartesian', '2.21.6', (K) => { const f = exp(mul(num(2), P('H_{*}'), K.X(0, 't', .4))); return { x: ['t', 'x', 'y', 'z'], g: [ONE, f, f, f] }; });
  put('bess', W, 'Bessel gravitational wave', '2.6.1', (K) => { const t = K.X(0, 't', .4), r = K.X(1, '\\rho', 1.3), [, Ct] = K.trig(0, t, 't'), J = (n) => (k) => { const x = 1.3 + .13 * SMP[k]; let s = 0, f = Math.pow(x / 2, n); for (let m = 0; m < 25; m++) { s += f; f *= -(x * x / 4) / ((m + 1) * (m + 1 + n)); } return s; }; let J1; const J0 = CT('bess:J0', 'J_0(\\rho)', { d: (j) => j === 1 ? neg(J1) : ZERO, val: J(0), br: true }); J1 = CT('bess:J1', 'J_1(\\rho)', { d: (j) => j === 1 ? sub(J0, div(J1, r)) : ZERO, val: J(1), br: true });
    const c = P('C_{*}'), U = mul(c, J0, Ct), Kf = mul(HALF, c, c, r, sub(mul(r, add(sq(J0), sq(J1))), mul(num(2), J0, J1, Ct, Ct))), f = exp(add(mul(num(-2), U), mul(num(2), Kf))); return { x: ['t', '\\rho', PH, 'z'], tx: { 0: 'e^{2K-2U}\\,', 1: 'e^{2K-2U}\\,', 2: '\\rho^2e^{-2U}\\,', 3: 'e^{2U}\\,' }, g: [f, f, mul(exp(mul(num(-2), U)), r, r), exp(mul(num(2), U))] }; }, 'U = C∗ J₀(ρ) cos t and K = ½C∗²ρ{ρ[J₀(ρ)² + J₁(ρ)²] − 2J₀(ρ)J₁(ρ)cos²t}, with Bessel functions J₀ and J₁.');
  put('plan', W, 'Plane gravitational wave', '2.19', (K) => { const p = K.F('p', [1, -1], false), q = K.F('q', [1, -1], false); return { x: ['t', 'x', 'y', 'z'], g: [ONE, ONE, sq(p), sq(q)], own: ['p', 'q'] }; }, 'p and q are free functions of u = t − x, and a prime is a derivative along u.');
  const b = P('b_{*}'), cyl = (K, h) => { const r = K.X(1, 'r', .8); return h ? K.hyp(1, r, 'r')[0] : r; };
  put('a1', D, 'Case AI', '2.18.1', (K) => { const r = K.X(1, 'r', 6), f = sub(ONE, div(b, r)); return { x: ['t', 'r', T2, PH], g: [f, inv(f), ...ang(K, sq(r))] }; });
  const lc = (key, name, sec, h, f, sw) => put(key, D, name, sec, (K) => { const z = K.X(3, 'z', .4), S = cyl(K, h), ff = f(z); return { x: ['t', 'r', PH, 'z'], tx: h ? { 3: '=\\frac{\\mathrm dz^2}{b_{*}/z-1}' } : null, g: sw ? [mul(z, z, S, S), sq(z), ff, inv(ff)] : [ff, sq(z), mul(z, z, S, S), inv(ff)] }; });
  const f2 = (z) => sub(div(b, z), ONE), f3 = (z) => inv(z);
  lc('a2', 'Case AII', '2.18.2', true, f2, false); lc('a3', 'Case AIII', '2.18.3', false, f3, false);
  put('b1', D, 'Case BI', '2.18.4', (K) => { const r = K.X(1, 'r', 6), [S] = sphere(K), f = sub(ONE, div(b, r)); return { x: ['t', 'r', T2, PH], g: [mul(r, r, S, S), inv(f), sq(r), f] }; });
  lc('b2', 'Case BII', '2.18.5', true, f2, true); lc('b3', 'Case BIII', '2.18.6', false, f3, true);
  put('cc', D, 'Case C', '2.18.7', (K) => { const x = K.X(1, 'x', .5), y = K.X(2, 'y', .3), a0 = P('a_{*}'), f = (u) => add(powInt(u, 3), mul(a0, u), b), fx = K.N('x', neg(f(x))), fy = K.N('y', f(neg(y))), w = pow(K.N('w', add(x, y)), num(-2)); return { x: ['t', 'x', 'y', PH], tx: { 0: '\\frac{F(y)}{(x+y)^2}\\,', 1: '=\\frac{\\mathrm dx^2}{(x+y)^2\\,G(x)}', 2: '=\\frac{\\mathrm dy^2}{(x+y)^2\\,F(y)}', 3: '\\frac{G(x)}{(x+y)^2}\\,' }, g: [mul(w, fy), mul(w, inv(fx)), mul(w, inv(fy)), mul(w, fx)] }; }, 'F(y) = b∗ − a∗y − y³ and G(x) = −(x³ + a∗x + b∗), both positive. The catalogue uses f(u) = u³ + au + b.');
  put('eins', O, 'Einstein static universe', '2.1.4', (K) => { const [S] = K.trig(1, K.X(1, '\\xi', .7), '\\xi'); return { x: ['\\psi', '\\xi', T2, PH], g: [ONE, ONE, ...ang(K, sq(S))] }; }, 'The catalogue lists it as compactified Minkowski space, which is conformal to it.');
  stat('mono', O, 'Barriola–Vilenkin monopole', '2.4', one, one, (r) => mul(sq(kk), r, r));
  put('worm', O, 'Morris–Thorne wormhole', '2.16', (K) => { const l = K.X(1, 'l', 1.2); return { x: ['t', 'l', T2, PH], g: [ONE, ONE, ...ang(K, K.N('y', add(sq(P('b_0')), sq(l))))] }; });
  /* metrics with off-diagonal terms: m = g_ij and v = g^ij (keys 'ij', i <= j, signature -+++), D = |det g|, tl = typeset terms with their signs */
  const full = (key, group, name, sec, f, note) => put(key, group, name, sec, (K) => ({ g: [], ...f(K) }), note);
  const radial = (key, tx, vars, val) => { const q = CT(key + ':3' + tx, tx, { d: (j) => vars(q)[j] || ZERO, val }); return q; };
  const xyz = (K, key, tx, v0 = [2.9, 3.4, 3.1]) => { let x, y, z; const at = (i) => (k) => v0[i] + .13 * SMP[k], q = radial(key, tx, (w) => [ZERO, div(x, w), div(y, w), div(z, w)], (k) => Math.hypot(at(0)(k), at(1)(k), at(2)(k))); x = K.X(1, 'x', v0[0]); y = K.X(2, 'y', v0[1]); z = K.X(3, 'z', v0[2], { sq: () => sub(sq(q), add(sq(x), sq(y))) }); return [q, x, y, z]; };
  const dO = '\\left(\\mathrm d\\vartheta^2+\\sin^2\\vartheta\\,\\mathrm d\\varphi^2\\right)', dd = (n) => '\\mathrm d' + n, two = num(2);
  full('mrot', M, 'Minkowski, rotating', '2.1.5', (K) => { const r = K.X(1, 'r', .6), w = P('\\omega_{*}'), r2 = sq(r); return { x: ['t', 'r', PH, 'z'], m: { '00': sub(mul(w, w, r2), ONE), '02': mul(w, r2), 11: ONE, 22: r2, 33: ONE }, v: { '00': NEG, '02': w, 11: ONE, 22: sub(inv(r2), sq(w)), 33: ONE }, D: r2, tl: [['-', '\\left(1-\\omega_{*}^2r^2\\right)\\mathrm dt^2'], ['+', '2\\omega_{*}r^2\\,\\mathrm dt\\,\\mathrm d\\varphi'], ['+', '\\mathrm dr^2'], ['+', 'r^2\\mathrm d\\varphi^2'], ['+', '\\mathrm dz^2']] }; });
  put('sisc', B, 'Schwarzschild, isotropic Cartesian', '2.2.3', (K) => { const [q] = xyz(K, 'sisc', '\\rho'), u = div(P('\\rho_s'), q), h = K.N('p', add(ONE, u)), f = powInt(h, 4); return { x: ['t', 'x', 'y', 'z'], tx: { 0: '\\left(\\frac{1-\\rho_s/\\rho}{1+\\rho_s/\\rho}\\right)^2', 1: '\\left(1+\\frac{\\rho_s}{\\rho}\\right)^4', 2: '\\left(1+\\frac{\\rho_s}{\\rho}\\right)^4', 3: '\\left(1+\\frac{\\rho_s}{\\rho}\\right)^4' }, g: [mul(sq(K.N('m', sub(ONE, u))), pow(h, num(-2))), f, f, f] }; }, 'Here ρ² = x² + y² + z² and ρ_s = r_s/4.');
  full('spc', B, 'Schwarzschild, pseudo-Cartesian', '2.2.2', (K) => { const [q, x, y, z] = xyz(K, 'spc', 'r'), X = [0, x, y, z], a = mul(rs, pow(q, num(-2)), inv(sub(q, rs))), b = neg(mul(rs, pow(q, num(-3)))), m = { '00': sub(div(rs, q), ONE) }, v = { '00': neg(inv(sch(q))) }; for (let i = 1; i < 4; i++) for (let j = i; j < 4; j++) { const t = mul(X[i], X[j]), o = i === j ? ONE : ZERO; m['' + i + j] = add(o, mul(a, t)); v['' + i + j] = add(o, mul(b, t)); } return { x: ['t', 'x', 'y', 'z'], m, v, D: ONE, tl: [['-', '\\left(1-\\frac{r_s}{r}\\right)\\mathrm dt^2'], ['+', '\\mathrm dx^2'], ['+', '\\mathrm dy^2'], ['+', '\\mathrm dz^2'], ['+', '\\frac{r_s\\left(x\\,\\mathrm dx+y\\,\\mathrm dy+z\\,\\mathrm dz\\right)^2}{r^2(r-r_s)}']] }; }, 'Here r² = x² + y² + z². The catalogue writes the spatial part out term by term.');
  const sph4 = (K, y2) => { const [a, b] = ang(K, y2); return { m: { 22: a, 33: b }, v: { 22: inv(a), 33: inv(b) } }; };
  full('ef', B, 'Schwarzschild, Eddington–Finkelstein', '2.2.4', (K) => { const r = K.X(1, 'r', 6), S = sph4(K, sq(r)), [Z] = sphere(K); return { x: ['v', 'r', T2, PH], m: { '00': neg(sch(r)), '01': ONE, ...S.m }, v: { '01': ONE, 11: sch(r), ...S.v }, D: mul(powInt(r, 4), Z, Z), tl: [['-', '\\left(1-\\frac{r_s}{r}\\right)\\mathrm dv^2'], ['+', '2\\,\\mathrm dv\\,\\mathrm dr'], ['+', 'r^2' + dO]] }; });
  full('pg', B, 'Schwarzschild, Painlevé–Gullstrand', '2.2.7', (K) => { const r = K.X(1, 'r', 6), S = sph4(K, sq(r)), [Z] = sphere(K), w = mul(sqrt(rs), pow(r, num(-1, 2))); return { x: ['T', 'r', T2, PH], m: { '00': neg(sch(r)), '01': w, 11: ONE, ...S.m }, v: { '00': NEG, '01': w, 11: sch(r), ...S.v }, D: mul(powInt(r, 4), Z, Z), tl: [['-', '\\mathrm dT^2'], ['+', '\\left(\\mathrm dr+\\sqrt{\\frac{r_s}{r}}\\,\\mathrm dT\\right)^2'], ['+', 'r^2' + dO]] }; });
  full('isr', B, 'Schwarzschild, Israel', '2.2.8', (K) => { const x = K.X(0, 'x', .7), y = K.X(1, 'y', 1.1), h = K.N('h', add(ONE, mul(x, y))), S = sph4(K, mul(rs, rs, h, h)), [Z] = sphere(K); return { x: ['x', 'y', T2, PH], m: { '00': mul(num(4), rs, rs, y, y, inv(h)), '01': mul(two, rs, rs), ...S.m }, v: { '01': mul(HALF, pow(rs, num(-2))), 11: neg(mul(y, y, pow(rs, num(-2)), inv(h))), ...S.v }, D: mul(num(4), powInt(rs, 8), powInt(h, 4), Z, Z), tl: [['+', '4r_s^2\\,\\mathrm dx\\left(\\mathrm dy+\\frac{y^2\\,\\mathrm dx}{1+xy}\\right)'], ['+', 'r_s^2(1+xy)^2' + dO]] }; }, 'The radius is r = r_s(1 + xy).');
  full('kerr', B, 'Kerr, Boyer–Lindquist', '2.14.1', (K) => { const r = K.X(1, 'r', 6), th = K.X(2, T2, 1), [S, Co] = K.trig(2, th, T2), a = P('a_{*}'), G = K.N('S', add(sq(r), mul(a, a, Co, Co)), '\\Sigma'), De = K.N('D', add(sub(sq(r), mul(rs, r)), sq(a)), '\\Delta'), iG = inv(G), iD = inv(De), s2 = sq(S), A_ = add(mul(add(sq(r), sq(a)), G), mul(rs, a, a, r, s2)); return { x: ['t', 'r', T2, PH], m: { '00': sub(mul(rs, r, iG), ONE), '03': neg(mul(rs, a, r, s2, iG)), 11: mul(G, iD), 22: G, 33: mul(s2, add(sq(r), sq(a), mul(rs, a, a, r, s2, iG))) }, v: { '00': neg(mul(A_, iG, iD)), '03': neg(mul(rs, a, r, iG, iD)), 11: mul(De, iG), 22: iG, 33: mul(sub(De, mul(a, a, s2)), iG, iD, pow(S, num(-2))) }, D: mul(G, G, s2), tl: [['-', '\\left(1-\\frac{r_sr}{\\Sigma}\\right)\\mathrm dt^2'], ['-', '\\frac{2r_sa_{*}r\\sin^2\\vartheta}{\\Sigma}\\,\\mathrm dt\\,\\mathrm d\\varphi'], ['+', '\\frac{\\Sigma}{\\Delta}\\,\\mathrm dr^2'], ['+', '\\Sigma\\,\\mathrm d\\vartheta^2'], ['+', '\\left(r^2+a_{*}^2+\\frac{r_sa_{*}^2r\\sin^2\\vartheta}{\\Sigma}\\right)\\sin^2\\vartheta\\,\\mathrm d\\varphi^2']] }; }, 'Here Σ = r² + a∗² cos²ϑ and Δ = r² − r_s r + a∗².');
  full('tnut', B, 'Taub–NUT', '2.24', (K) => { const r = K.X(1, 'r', 6), th = K.X(2, T2, 1), [S, Co] = K.trig(2, th, T2), l = P('\\ell_{*}'), MM = P('M_{*}'), G = K.N('S', add(sq(r), sq(l)), '\\Sigma'), De = K.N('D', sub(sub(sq(r), mul(two, MM, r)), sq(l)), '\\Delta'), F = mul(De, inv(G)), w = mul(two, l, Co), iS = pow(S, num(-2)); return { x: ['t', 'r', T2, PH], m: { '00': neg(F), '03': neg(mul(w, F)), 11: inv(F), 22: G, 33: sub(mul(G, S, S), mul(w, w, F)) }, v: { '00': add(neg(inv(F)), mul(w, w, inv(G), iS)), '03': neg(mul(w, inv(G), iS)), 11: F, 22: inv(G), 33: mul(inv(G), iS) }, D: mul(G, G, S, S), tl: [['-', '\\frac{\\Delta}{\\Sigma}\\left(\\mathrm dt+2\\ell_{*}\\cos\\vartheta\\,\\mathrm d\\varphi\\right)^2'], ['+', '\\Sigma\\left(\\frac{\\mathrm dr^2}{\\Delta}+\\mathrm d\\vartheta^2+\\sin^2\\vartheta\\,\\mathrm d\\varphi^2\\right)']] }; }, 'Here Σ = r² + ℓ∗² and Δ = r² − 2M∗r − ℓ∗².');
  full('suld', B, 'Sultana–Dyer', '2.23', (K) => { const t = K.X(0, 't', 1.4), r = K.X(1, 'r', 6), u = div(mul(two, P('M_{*}')), r), t4 = powInt(t, 4), i4 = pow(t, num(-4)), S = sph4(K, mul(t4, r, r)), [Z] = sphere(K); return { x: ['t', 'r', T2, PH], m: { '00': mul(t4, sub(u, ONE)), '01': mul(t4, u), 11: mul(t4, add(ONE, u)), ...S.m }, v: { '00': neg(mul(i4, add(ONE, u))), '01': mul(i4, u), 11: mul(i4, sub(ONE, u)), ...S.v }, D: mul(powInt(t, 16), powInt(r, 4), Z, Z), tl: [['-', 't^4\\left(1-\\frac{2M_{*}}{r}\\right)\\mathrm dt^2'], ['+', '\\frac{4M_{*}t^4}{r}\\,\\mathrm dt\\,\\mathrm dr'], ['+', 't^4\\left(1+\\frac{2M_{*}}{r}\\right)\\mathrm dr^2'], ['+', 't^4r^2' + dO]] }; }, 'A black hole in an expanding universe. The catalogue prints it with signature (+−−−).');
  const s22 = sqrt(two);
  full('godl', C, 'Gödel, cylindrical', '2.10.1', (K) => { const r = K.X(1, 'r', .7), a = P('a_{*}'), q = mul(num(1, 4), r, r, pow(a, num(-2))), h = K.N('h', add(ONE, q)), r2 = sq(r), w = mul(inv(s22), inv(a)); return { x: ['t', 'r', PH, 'z'], m: { '00': NEG, '02': neg(mul(r2, w)), 11: inv(h), 22: mul(r2, sub(ONE, q)), 33: ONE }, v: { '00': neg(mul(sub(ONE, q), inv(h))), '02': neg(mul(w, inv(h))), 11: h, 22: mul(inv(r2), inv(h)), 33: ONE }, D: r2, tl: [['-', '\\mathrm dt^2'], ['-', '\\frac{2r^2}{\\sqrt2\\,a_{*}}\\,\\mathrm dt\\,\\mathrm d\\varphi'], ['+', '\\frac{\\mathrm dr^2}{1+r^2/4a_{*}^2}'], ['+', 'r^2\\left(1-\\frac{r^2}{4a_{*}^2}\\right)\\mathrm d\\varphi^2'], ['+', '\\mathrm dz^2']] }; }, 'The source is rotating dust with a cosmological constant.');
  full('gods', C, 'Gödel, scaled cylindrical', '2.10.2', (K) => { const r = K.X(1, '\\bar R', .7), g = sq(P('r_{G*}')), h = K.N('h', add(ONE, sq(r))), r2 = sq(r), ig = inv(g); return { x: ['T', '\\bar R', PH, 'Z'], m: { '00': neg(g), '02': neg(mul(g, s22, r2)), 11: mul(g, inv(h)), 22: mul(g, r2, sub(ONE, r2)), 33: g }, v: { '00': neg(mul(ig, sub(ONE, r2), inv(h))), '02': neg(mul(ig, s22, inv(h))), 11: mul(ig, h), 22: mul(ig, inv(r2), inv(h)), 33: ig }, D: mul(powInt(g, 4), r2), tl: [['-', 'r_{G*}^2\\mathrm dT^2'], ['-', '2\\sqrt2\\,r_{G*}^2\\bar R^2\\,\\mathrm dT\\,\\mathrm d\\varphi'], ['+', '\\frac{r_{G*}^2\\mathrm d\\bar R^2}{1+\\bar R^2}'], ['+', 'r_{G*}^2\\bar R^2\\left(1-\\bar R^2\\right)\\mathrm d\\varphi^2'], ['+', 'r_{G*}^2\\mathrm dZ^2']] }; }, 'The catalogue writes R for R̄.');
  const jval = (n, x) => { let s = 0, f = Math.pow(x / 2, n); for (let m = 0; m < 25; m++) { s += f; f *= -(x * x / 4) / ((m + 1) * (m + 1 + n)); } return s; };
  const bes = (key, q, val) => { let J1; const J0 = CT(key + ':J0', 'J_0(\\rho)', { d: (j) => neg(mul(J1, DX(j, q))), val: (k) => jval(0, val(k)), br: true }); J1 = CT(key + ':J1', 'J_1(\\rho)', { d: (j) => mul(sub(J0, div(J1, q)), DX(j, q)), val: (k) => jval(1, val(k)), br: true }); return [J0, J1]; };
  const kf = (q, J0, J1, Ct) => mul(HALF, sq(P('C_{*}')), q, sub(mul(q, add(sq(J0), sq(J1))), mul(two, J0, J1, Ct, Ct)));
  full('besc', W, 'Bessel gravitational wave, Cartesian', '2.6.2', (K) => { const t = K.X(0, 't', .4), [, Ct] = K.trig(0, t, 't'); let x, y; const at = (i) => (k) => [.8, 1.1][i] + .13 * SMP[k], val = (k) => Math.hypot(at(0)(k), at(1)(k)), q = radial('besc', '\\rho', (w) => [ZERO, div(x, w), div(y, w)], val); x = K.X(1, 'x', .8); y = K.X(2, 'y', 1.1, { sq: () => sub(sq(q), sq(x)) }); const [J0, J1] = bes('besc', q, val), U = mul(P('C_{*}'), J0, Ct), Kf = kf(q, J0, J1, Ct), i2 = pow(q, num(-2)), e = (a, b) => exp(add(mul(num(a), U), mul(num(b), Kf))), c = [x, y], bl = (i, j, u, k) => add(i === j ? e(u, 0) : ZERO, mul(i2, c[i], c[j], sub(e(u, k), e(u, 0))));
    return { x: ['t', 'x', 'y', 'z'], m: { '00': neg(e(-2, 2)), 11: bl(0, 0, -2, 2), 12: bl(0, 1, -2, 2), 22: bl(1, 1, -2, 2), 33: e(2, 0) }, v: { '00': neg(e(2, -2)), 11: bl(0, 0, 2, -2), 12: bl(0, 1, 2, -2), 22: bl(1, 1, 2, -2), 33: e(-2, 0) }, D: e(-4, 4), tl: [['-', 'e^{2K-2U}\\mathrm dt^2'], ['+', '\\frac{e^{-2U}}{\\rho^2}\\left[\\left(e^{2K}x^2+y^2\\right)\\mathrm dx^2+2xy\\left(e^{2K}-1\\right)\\mathrm dx\\,\\mathrm dy+\\left(x^2+e^{2K}y^2\\right)\\mathrm dy^2\\right]'], ['+', 'e^{2U}\\mathrm dz^2']] }; }, 'U = C∗ J₀(ρ) cos t and K = ½C∗²ρ{ρ[J₀(ρ)² + J₁(ρ)²] − 2J₀(ρ)J₁(ρ)cos²t}, with ρ² = x² + y².');
  full('hali', W, 'Halilsoy standing wave', '2.11', (K) => { const t = K.X(0, 't', .4), q = K.X(1, '\\rho', 1.3), [St, Ct] = K.trig(0, t, 't'), [J0, J1] = bes('hali', q, (k) => 1.3 + .13 * SMP[k]), U = mul(P('C_{*}'), J0, Ct), al2 = () => valS('\\alpha_{*}'), vv = (g) => (k) => { const u = evalf(U, catEnv(k)); return Math.cosh(al2()) ** 2 * Math.exp(-2 * u) + g * Math.sinh(al2()) ** 2 * Math.exp(2 * u); }, sh = CT('hali:4s', '\\sinh(2\\alpha_{*})', { kind: 'par', d: () => ZERO, val: () => Math.sinh(2 * al2()), pw: (e) => '\\sinh^{' + e + '}(2\\alpha_{*})' }); let V; const Wd = CT('hali:5W', 'W', { d: (j) => mul(two, DX(j, U), V), val: (k) => -vv(-1)(k), sq: () => sub(sq(V), sq(sh)) }); V = CT('hali:6V', 'V', { d: (j) => mul(two, DX(j, U), Wd), val: vv(1) });
    const Kf = kf(q, J0, J1, Ct), a = neg(mul(two, P('C_{*}'), sh, q, J1, St)), e2 = exp(mul(two, Kf)), em = exp(mul(num(-2), Kf)), iV = inv(V), q2 = sq(q);
    return { x: ['t', '\\rho', PH, 'z'], m: { '00': neg(mul(V, e2)), 11: mul(V, e2), 22: add(mul(V, q2), mul(a, a, iV)), 23: mul(a, iV), 33: iV }, v: { '00': neg(mul(iV, em)), 11: mul(iV, em), 22: mul(iV, inv(q2)), 23: neg(mul(a, iV, inv(q2))), 33: add(V, mul(a, a, iV, inv(q2))) }, D: mul(V, V, e2, e2, q2), tl: [['-', 'Ve^{2K}\\mathrm dt^2'], ['+', 'Ve^{2K}\\mathrm d\\rho^2'], ['+', 'V\\rho^2\\mathrm d\\varphi^2'], ['+', '\\frac1V\\left(\\mathrm dz+A\\,\\mathrm d\\varphi\\right)^2']] }; }, 'V = cosh²α∗ e^(−2U) + sinh²α∗ e^(2U) and A = −2C∗ sinh(2α∗) ρ J₁(ρ) sin t, with U = C∗ J₀(ρ) cos t and K as in the Bessel wave. In the results W = sinh²α∗ e^(2U) − cosh²α∗ e^(−2U).');
  full('alcu', O, 'Alcubierre warp', '2.3', (K) => { const V = K.F('v', [1], true, .6), val = (i) => (k) => [1.1, .8, .9][i] + .13 * SMP[k]; let x, y, z; const q = radial('alcu', '\\bar r', (w) => [neg(div(mul(V, x), w)), div(x, w), div(y, w), div(z, w)], (k) => Math.hypot(val(0)(k), val(1)(k), val(2)(k))); x = CT('alcu:0X', '\\bar x', { d: (j) => (j === 0 ? neg(V) : j === 1 ? ONE : ZERO), val: val(0) }); y = K.X(2, 'y', .8); z = K.X(3, 'z', .9, { sq: () => sub(sq(q), add(sq(x), sq(y))) });
    const g = (n) => CT('alcu:ff' + n, n < 4 ? 'f' + "'".repeat(n) : 'f^{(' + n + ')}', { kind: 'fun', br: n > 0, d: (j) => mul(g(n + 1), DX(j, q)), val: (k) => (n ? .3 : .5) + .4 * hash('f' + n, k + 1) }), w = mul(V, g(0)); return { x: ['t', 'x', 'y', 'z'], own: ['v', 'f'], m: { '00': sub(sq(w), ONE), '01': neg(w), 11: ONE, 22: ONE, 33: ONE }, v: { '00': NEG, '01': neg(w), 11: sub(ONE, sq(w)), 22: ONE, 33: ONE }, D: ONE, tl: [['-', '\\mathrm dt^2'], ['+', '\\left(\\mathrm dx-vf\\,\\mathrm dt\\right)^2'], ['+', '\\mathrm dy^2'], ['+', '\\mathrm dz^2']] }; }, 'The bubble moves with speed v(t) = dx_s/dt, x̄ = x − x_s(t), r̄² = x̄² + y² + z², and f(r̄) is any bubble shape. The catalogue writes v_s and r_s.');
  full('sstr', O, 'Straight spinning string', '2.22', (K) => { const q = K.X(1, '\\rho', 2.2), a = P('a_{*}'), k2 = mul(sq(kk), sq(q)), ik = inv(k2); return { x: ['t', '\\rho', PH, 'z'], m: { '00': NEG, '02': a, 11: ONE, 22: sub(k2, sq(a)), 33: ONE }, v: { '00': sub(mul(a, a, ik), ONE), '02': mul(a, ik), 11: ONE, 22: ik, 33: ONE }, D: k2, tl: [['-', '\\left(\\mathrm dt-a_{*}\\mathrm d\\varphi\\right)^2'], ['+', '\\mathrm d\\rho^2'], ['+', 'k_{*}^2\\rho^2\\mathrm d\\varphi^2'], ['+', '\\mathrm dz^2']] }; }, 'It is flat away from the string.');
  return L;
})();
const I4 = [0, 1, 2, 3], DX = (i, x) => deriv(x, (a) => a.d && a.t === 'cat' ? a.d(i) : null);
const fld = (q, dep, m = [0, 0, 0, 0], names) => CT('~' + q + '|' + dep.join('') + '|' + m.join(), m.map((n, i) => n ? '\\partial_{' + names[i] + '}' + (n > 1 ? '^{' + n + '}' : '') : '').join('') + q, { kind: 'fld', q, m, br: m.some((n) => n), d: (i) => dep.includes(i) ? fld(q, dep, m.map((n, j) => n + (i === j ? 1 : 0)), names) : ZERO, val: (k) => .3 + hash(q + m.join(), k + 1) });
function catGeo(M, s, c, pert, dep) { // metric as a matrix; pert names the one quantity that gets a small change
  const names = M.x, sg = [-s, s, s, s], g0 = M.g.map((x, i) => mul(num(sg[i]), x)), g0i = M.m ? [] : g0.map((x) => pow(x, NEG)), H = pert ? mul(A(EPS), fld('~h', I4, undefined, names)) : ZERO, z = () => I4.map(() => I4.map(() => ZERO));
  const gm = z(), gim = z(); let D0 = null; if (M.m) { for (const i of I4) for (let j = i; j < 4; j++) { gm[i][j] = gm[j][i] = mul(num(s), M.m['' + i + j] || ZERO); gim[i][j] = gim[j][i] = mul(num(s), M.v['' + i + j] || ZERO); } D0 = M.D; if (pert && pert.g) { const [i, j] = pert.g, b = gim.map((R) => R.slice()), d = i !== j; gm[i][j] = add(gm[i][j], H); if (d) gm[j][i] = add(gm[j][i], H); for (const p of I4) for (const q of I4) { const y = d ? add(mul(b[p][i], b[j][q]), mul(b[p][j], b[i][q])) : mul(b[p][i], b[i][q]); if (!y.zero) gim[p][q] = sub(b[p][q], mul(H, y)); } if (!b[i][j].zero) D0 = add(D0, mul(num(d ? 2 : 1), D0, b[i][j], H)); } }
  else I4.forEach((i) => { gm[i][i] = g0[i]; gim[i][i] = g0i[i]; }); if (!M.m && pert && pert.g) { const [i, j] = pert.g; if (i === j) { gm[i][i] = add(g0[i], H); gim[i][i] = sub(g0i[i], mul(H, g0i[i], g0i[i])); } else { gm[i][j] = gm[j][i] = H; gim[i][j] = gim[j][i] = neg(mul(H, g0i[i], g0i[j])); } }
  const D = DX, sum = (f) => I4.reduce((x, l) => { const y = f(l); return y.zero ? x : add(x, y); }, ZERO), nz = (a, b) => a.zero ? ZERO : ((y) => y.zero ? ZERO : mul(a, y))(b());
  const dg = I4.map((k) => gm.map((R) => R.map((x) => x.zero ? ZERO : D(k, x)))), G1 = I4.map((l) => I4.map((m) => I4.map((n) => simp(mul(HALF, sub(add(dg[m][l][n], dg[n][l][m]), dg[l][m][n]))))));
  const Gam = I4.map((r) => I4.map((m) => I4.map((n) => simp(sum((l) => nz(gim[r][l], () => G1[l][m][n]))))));
  let _r4, _r2, _r0, _low, _gb;
  const riem = () => { if (_r4) return _r4; _r4 = I4.map(() => I4.map(() => z())); for (const r of I4) for (const q of I4) for (const m of I4) for (let n = m + 1; n < 4; n++) { const x = simp(mul(num(c), add(sub(D(m, Gam[r][n][q]), D(n, Gam[r][m][q])), sum((l) => sub(nz(Gam[r][m][l], () => Gam[l][n][q]), nz(Gam[r][n][l], () => Gam[l][m][q])))))); _r4[r][q][m][n] = x; _r4[r][q][n][m] = neg(x); } return _r4; };
  const ric = () => _r2 || (_r2 = I4.map((q) => I4.map((n) => simp(sum((m) => riem()[m][q][m][n]))))), scal = () => _r0 || (_r0 = simp(sum((m) => sum((n) => nz(gim[m][n], () => ric()[m][n])))));
  const low = () => { if (_low) return _low; const o = []; for (const a of I4) for (const b of I4) for (const m of I4) for (const n of I4) o.push(simp(sum((l) => nz(gm[a][l], () => riem()[l][b][m][n])))); return _low = o; };
  const act = (T, r, k) => { const st = 4 ** (r - 1 - k); return T.map((_, p) => { const i = Math.floor(p / st) % 4; const y = sum((l) => nz(gim[i][l], () => T[p + (l - i) * st])); return M.m ? simp(y) : y; }); };
  const sqr = (T, r) => { let U = T; for (let k = 0; k < r; k++) U = act(U, r, k); let x = ZERO; T.forEach((y, p) => { if (!y.zero && !U[p].zero) x = add(x, mul(y, U[p])); }); return x; };
  const ric2 = () => sqr(ric().flat(), 2), krt = () => sqr(low(), 4), gb = () => _gb || (_gb = (M.m ? simp : (y) => y)(add(mul(scal(), scal()), mul(num(-4), ric2()), krt())));
  const field = (q) => { const x = fld(q, dep || [], undefined, names); return pert && pert.q === q ? add(x, H) : x; };
  return { bg: 'cat', mat: true, s, c, names, g: g0, gm, gim, Gam, D, riem, ric, scal, gb, low, ric2, krt, field, det: D0 || neg(mul(...I4.map((i) => gm[i][i]))), vars: [] };
}
/* cancel common factors: every sum in a denominator is multiplied out and divided back where possible */
function pdiv(x, B) { // exact division of generalised polynomials, or null
  const ids = new Map(), all = [...x.t.values(), ...B.t.values()]; for (const m of all) for (const [a] of m.f) if (a.t !== 'num') ids.set(a, 0); const at = [...ids.keys()].sort(cmp), N = at.length; at.forEach((a, i) => ids.set(a, i));
  const ev = new Map(), val = (e) => { let r = ev.get(e.key); if (r === undefined) { const n = isNum(e); r = n ? qnum(n) : evalf(e, catEnv(0)); ev.set(e.key, r); } return r; };
  const vec = (m) => { const o = new Float64Array(N); for (const [a, e] of m.f) if (a.t !== 'num') { const i = ids.get(a); if (i === undefined) return null; o[i] = val(e); } return o; }, low = (y) => { const o = new Float64Array(N).fill(Infinity); for (const m of y) { const w = vec(m); for (let i = 0; i < N; i++) if (w[i] < o[i]) o[i] = w[i]; } return o; };
  const gt = (p, q) => { for (let i = 0; i < N; i++) { const d = p[i] - q[i]; if (d > 1e-9) return true; if (d < -1e-9) return false; } return false; }, top = (M) => { let b = null; for (const z of M.values()) if (!b || gt(z.w, b.w)) b = z; return b; };
  const P = new Map(), BM = new Map(); for (const [k, m] of x.t) P.set(k, { m, w: vec(m) }); for (const [k, m] of B.t) BM.set(k, { m, w: vec(m) }); const lb = low(B.t.values()), lx = low(x.t.values()), L = top(BM).m, iL = invMono(L.c, L.f), cap = 6 * x.t.size + 60, q = new Map(); let n = 0;
  while (P.size) { if (++n > cap) return null; if ((n & 15) === 0) tick(); const z = top(P), t = mul(mono(z.m.c, z.m.f), iL); for (const m of t.t.values()) { const w = vec(m); if (!w) return null; for (let i = 0; i < N; i++) if (w[i] < lx[i] - lb[i] - 1e-9) return null; }
    for (const [k, m] of t.t) { const o = q.get(k); q.set(k, o ? { c: qa(o.c, m.c), f: m.f } : m); }
    for (const [k, m] of mul(t, B).t) { const o = P.get(k); if (o) { const c = qa(o.m.c, qm(m.c, Q(-1))); if (c.n === 0n) P.delete(k); else o.m = { c, f: o.m.f }; } else { const w = vec(m); if (!w) return null; P.set(k, { m: { c: qm(m.c, Q(-1)), f: m.f }, w }); } } } return new E(q);
}
const fracKey = (e) => { const c = e.t.get(''), q = c ? c.c : Q0, fl = q.n >= 0n ? q.n / q.d : -((-q.n + q.d - 1n) / q.d); return sub(e, mono(Q(fl), [])).key; };
function classes(x) { // powers of one sum that differ by a fraction are independent of each other
  const C = new Map(); for (const [k, m] of x.t) { let s = ''; for (const [a, e] of m.f) if (a.t === 'sum' || a.def) { const f = fracKey(e); if (f) s += a.k + '^' + f + ';'; } if (!C.has(s)) C.set(s, new Map()); C.get(s).set(k, m); } return [...C.values()].map((m) => new E(m));
}
function factored(x) { // x = P * prod(a^k): P has no denominators left
  const cl = x.t.size > 1 ? classes(x) : []; if (cl.length > 1) { const p = cl.map((y) => { const z = fact1(y); return z.P.zero ? ZERO : z.fac.length ? mul(z.P, ...z.fac.map(([a, e]) => A(a, e))) : z.P; }).filter((y) => !y.zero); return p.length === 1 ? fact1(p[0]) : { P: p.length ? add(...p) : ZERO, fac: [] }; } return fact1(x);
}
function fact1(x) {
  const fac = []; if (x.zero) return { P: x, fac };
  for (let g = 0; g < 8; g++) {
    const seen = new Map(); for (const m of x.t.values()) for (const [a, e] of m.f) if (a.t === 'sum' || a.sq || a.def) { const n = isNum(e); if (!seen.has(a)) seen.set(a, []); seen.get(a).push(e); }
    let hit = false;
    for (const a of seen.keys()) {
      let es = [...x.t.values()].map((m) => (m.f.find(([b]) => b === a) || [0, ZERO])[1]), base = es[0]; if (!es.every((e) => isInt(isNum(sub(e, base))))) continue;
      let lo = base; for (const e of es) if (isNum(sub(e, lo)).n < 0n) lo = e; if (lo.zero || (a.sq && isNum(lo) && isNum(lo).n > 0n)) continue; if (a.t !== 'sum' && isNum(lo) === null) continue;
      x = mul(x, A(a, neg(lo))); fac.push([a, lo]); hit = true; if (x.zero) return { P: x, fac: [] };
    }
    let sb = false; for (const m of x.t.values()) if (m.f.some(([a, e]) => a.def && isInt(isNum(e)) && isNum(e).n > 0n)) { sb = true; break; }
    if (sb) { let y = ZERO; const parts = []; for (const m of x.t.values()) { let z = mono(m.c, m.f.filter(([a]) => !a.def)); for (const [a, e] of m.f) if (a.def) z = mul(z, isInt(isNum(e)) && isNum(e).n > 0n ? powInt(a.def, Number(isNum(e).n)) : A(a, e)); parts.push(z); } y = add(...parts); x = y; if (x.zero) return { P: x, fac: [] }; } else if (!hit) break;
  }
  const mg = new Map(); for (const [a, e] of fac) mg.set(a, add(mg.get(a) || ZERO, e));
  const c = content(x); x = mul(x, invMono(Q1, c.f)); const out = [];
  for (let [a, e] of mg) { const y = a.def || (a.t === 'sum' ? a.x : a.sq()), st = a.sq ? num(2) : ONE; for (let i = 0; i < 60 && (a.def || !e.zero) && (a.def || !(isNum(e) && isNum(e).n > 0n)) && !x.single; i++) { const d = pdiv(x, y); if (!d) break; x = d; e = add(e, st); } if (!e.zero) out.push([a, e]); }
  return { P: mul(x, mono(Q1, c.f)), fac: out };
}
const simp = (x) => { if (DUAL) { const [y, e] = split(x); if (!e.zero) { const H = new Map(); for (const m of e.t.values()) { const h = m.f.find(([a]) => a.q === '~h')[0]; if (!H.has(h)) H.set(h, []); H.get(h).push(mono(m.c, m.f.filter(([a]) => a !== EPS && a !== h))); } const l = y.zero ? [] : [simp(y)]; for (const [h, p] of H) { const z = simp(add(...p)); if (!z.zero) l.push(mul(A(EPS), A(h), z)); } return l.length ? add(...l) : ZERO; } } if (x.t.size < 2 || !MEMO) return simp0(x); const k = x.key; let y = MEMO.get(k); if (!y) { y = simp0(x); if (MEMO.size > 20000) MEMO.clear(); MEMO.set(k, y); } return y; };
let MEMO = null;
const simp0 = (x) => { const { P, fac } = factored(x); return P.zero ? ZERO : fac.length ? mul(P, ...fac.map(([a, e]) => A(a, e))) : P; };
function cosForm(P) { // write even powers of a sine through the cosine when that is shorter
  if (P.t.size < 4) return P; let S = null; for (const m of P.t.values()) for (const [a, e] of m.f) if (a.alt && isInt(isNum(e)) && isNum(e).n > 1n) S = a; if (!S) return P; const C = S.alt(), l = [];
  for (const m of P.t.values()) { const f = m.f.find(([a]) => a === S), n = f ? isNum(f[1]) : Q0; if (!isInt(n) || n.n < 0n) return P; const h = Number(n.n / 2n), o = m.f.filter(([a]) => a !== S); if (n.n % 2n) o.push([S, ONE]); l.push(mul(mono(m.c, o), powInt(sub(ONE, mul(C, C)), h))); } const y = add(...l); return y.t.size < P.t.size ? y : P;
}
function texF(x) { // typeset as one fraction
  let { P, fac } = factored(x); if (P.zero) return '0'; P = cosForm(P); if (!fac.length) return P.single ? tex(P) : texGroup(P); const c = content(P); let y = mul(P, invMono(c.c, c.f)), sg = Q1; if (tex(y)[0] === '-') { y = neg(y); sg = Q(-1); }
  const f = [...c.f, ...fac]; if (!(isNum(y) && qs(isNum(y)) === '1')) f.push([atom({ t: 'sum', x: y, k: '|(' + y.key + ')' }), ONE]);
  if (P.t.size > 4 && !(isNum(y))) { const g = new Map(); for (const [a, e] of [...c.f, ...fac]) g.set(a, add(g.get(a) || ZERO, e)); const h = [...g].filter(([, e]) => !e.zero); return (sg.n < 0n ? '-' : '') + (h.length || qs(c.c) !== '1' ? texMono(c.c, h) : '') + '\\Bigl[' + texGroup(y) + '\\Bigr]'; } // breaks over lines
  const m = new Map(); for (const [a, e] of f) m.set(a, add(m.get(a) || ZERO, e)); return (sg.n < 0n ? '-' : '') + texMono(c.c, [...m].filter(([, e]) => !e.zero));
}
/* ---------- first variation on a given spacetime ---------- */
function linear(L) { // Euler expression of the part of L that is linear in the small change
  const C = new Map(); for (const m of split(L)[1].t.values()) { const h = m.f.find(([a]) => a.q === '~h')[0], k = h.m.join(); if (!C.has(k)) C.set(k, { m: h.m, t: ZERO, l: [] }); C.get(k).l.push(mono(m.c, m.f.filter(([a]) => a !== EPS && a !== h))); }
  let r = ZERO; for (const { m, l } of C.values()) { let x = add(...l); x = simp(x); m.forEach((n, i) => { for (let j = 0; j < n; j++) x = simp(neg(DX(i, x))); }); r = add(r, x); } return simp(r);
}
function equations(o, M, ast, syms, defs, dep) {
  const run = (pert) => { const geo = catGeo(M, o.s, o.c, pert, dep), ctx = evaluator(geo, syms, defs), T = ctx.ev(ast); if (T.ix.length) throw new Fail('index', 'The action has a free index: ' + T.ix.map((i) => nm(i.n)).join(', ') + '. Every index must be summed.'); return { L: T.v[0], geo, used: ctx.used }; };
  DUAL = true; try {
    const b = run(null), qs = [...b.used], P = [], out = []; const rt = pow(b.geo.det, num(-1, 2));
    for (let i = 0; i < 4; i++) for (let j = i; j < 4; j++) { const e = linear(run({ g: [i, j] }).L); P.push({ i, j, p: i === j ? e : mul(HALF, e) }); }
    const at = (i, j) => P.find((x) => x.i === Math.min(i, j) && x.j === Math.max(i, j)).p, gm = b.geo.gm, low2 = (i, j) => { const l = []; for (const a of I4) if (!gm[i][a].zero) for (const c of I4) if (!gm[j][c].zero && !at(a, c).zero) l.push(mul(gm[i][a], gm[j][c], at(a, c))); return l.length ? add(...l) : ZERO; };
    const E = P.map(({ i, j, p }) => ({ i, j, e: M.m ? simp(mul(num(-2), rt, low2(i, j))) : simp(mul(num(-2), rt, b.geo.g[i], b.geo.g[j], p)) })), F = qs.map((q) => ({ q, d: linear(run({ q }).L) }));
    const vec = {}; F.forEach((f) => { const k = I4.findIndex((i) => f.q.endsWith('_{' + M.x[i] + '}')), n = k < 0 ? '' : f.q.slice(0, -('_{' + M.x[k] + '}').length); if (k >= 0 && I4.every((i) => qs.includes(n + '_{' + M.x[i] + '}'))) (vec[n] = vec[n] || [])[k] = f; else f.sc = true; });
    const id = I4.map((n) => { let x = ZERO; for (const m of I4) for (const a of I4) { if (!gm[a][n].zero) x = add(x, mul(num(-2), DX(m, mul(at(m, a), gm[a][n])))); if (!gm[m][a].zero) x = add(x, mul(at(m, a), DX(n, gm[m][a]))); } for (const f of F) x = add(x, mul(f.d, DX(n, b.geo.field(f.q)))); for (const v4 of Object.values(vec)) for (const m of I4) x = sub(x, DX(m, mul(v4[m].d, b.geo.field(v4[n].q)))); return x; });
    return { geo: b.geo, L: b.L, qs, E, F: F.map((f) => ({ q: f.q, sc: !!f.sc, e: simp(mul(rt, f.d)) })), id: id.map((x) => czero(x) ? ZERO : simp(mul(rt, x))) };
  } finally { DUAL = false; }
}
const czero = (x) => { if (x.zero) return true; for (const k of [0, 1, 2]) { const en = catEnv(k); let s = 0, m = 0; for (const u of x.t.values()) { const y = evalf(new E(new Map([['k', u]])), en); s += y; m += Math.abs(y); } if (!(Math.abs(s) < 1e-8 * Math.max(m, 1e-30))) return false; } return true; };
function catCheck(M, r) { // which conditions make this spacetime a solution, with the other fields constant
  const pos = (c) => { const lo = new Map(); for (const m of c.t.values()) for (const [a, e] of m.f) { const n = isNum(e); if (n && n.n < 0n && (!lo.has(a) || qnum(n) < qnum(lo.get(a)))) lo.set(a, n); } for (const [a, n] of lo) c = mul(c, A(a, mono(Q(-n.n, n.d), []))); return c; };
  const put = (l, c) => { c = pos(c); c = mul(c, invMono(Q1, content(c).f.filter(([a]) => a.t === 'num' || (a.t === 'sym' && (NONZERO.test(a.n) || /_\{\*\}$|^R_b$|^\\rho_s$/.test(a.n) && !/^\\phi/.test(a.n))) || (a.kind === 'fun' && !/['\\]/.test(a.tex))))); const k = content(c); c = mul(c, invMono(k.c, [])); if (isNum(c)) return false; if (c.single) c = mono(Q1, [...c.t.values()][0].f.map(([a, e]) => { const n = isNum(e); return [a, n && n.n > 0n && a.t !== 'exp' ? ONE : e]; })); if (/^-/.test(tex(c))) c = neg(c); if (!l.some((d) => d.key === c.key || d.key === neg(c).key)) l.push(c); return true; };
  const put1 = {}, val = (a) => { const m = a.q.match(/^(.*)_\{(.*)\}$/), i = m ? M.x.indexOf(m[2]) : -1; let y = i >= 0 ? (M.A && M.A[i] && r.vec1 ? M.A[i] : ZERO) : put1[a.q] || (put1[a.q] = sym(a.q + '_{*}')); a.m.forEach((n, k) => { for (let j = 0; j < n; j++) y = DX(k, y); }); return y; };
  const co = (x) => { let h = false; walk(x, (b) => { if (b.kind === 'x') h = true; }); return h; }; let cond = [], open = false;
  for (const { e } of [...r.E, ...r.F]) { if (e.zero) continue; const y = factored(subst(e, (a) => a.kind === 'fld' ? val(a) : null, simp)).P; if (y.zero || czero(y)) continue; const by = new Map(); let bad = false;
    for (const t of y.t.values()) { const c = [], s = []; for (const [a, p] of t.f) { if (a.t === 'fun' || a.t === 'bf') { if (a.a.some(co)) bad = true; } (a.kind === 'x' || (a.t === 'exp' && co(p)) || (a.t === 'sum' && co(a.x)) ? c : s).push([a, p]); } const k = fkey(c); by.set(k, add(by.get(k) || ZERO, mono(t.c, s))); }
    if (bad) { open = true; continue; } for (const c of by.values()) if (!c.zero && !put(cond, c)) return { status: 'no', cond: [] }; }
  if (open) return { status: 'open', cond: [] };
  for (let g = 0; g < 5; g++) { const lone = (c) => c.single && [...c.t.values()][0].f.length === 1, z = new Set(cond.filter(lone).map((c) => [...c.t.values()][0].f[0][0])), nx_ = cond.filter(lone); if (!z.size) break; for (const c of cond) if (!lone(c)) { let d = ZERO; for (const m of c.t.values()) if (!m.f.some(([b]) => z.has(b))) d = add(d, mono(m.c, m.f)); if (!d.zero && !put(nx_, d)) return { status: 'no', cond: [] }; } const same = nx_.length === cond.length && nx_.every((c) => cond.some((d) => d.key === c.key)); cond = nx_; if (same) break; }
  for (const a of cond) for (const b of cond) if (a !== b) for (const [k, m] of a.t) if (k && b.t.has(k)) { const d = sub(a, scale(b, qm(m.c, Q(b.t.get(k).c.d, b.t.get(k).c.n)))); if (!d.zero && isNum(d)) return { status: 'no', cond: [] }; }
  cond = cond.filter((c) => !(c.single && cond.some((d) => d !== c && d.single && [...d.t.values()][0].f.every(([a]) => [...c.t.values()][0].f.some(([b]) => a === b)))));
  return { status: cond.length ? 'if' : 'yes', cond: cond.sort((a, b) => a.t.size - b.t.size), k: Object.keys(put1) };
}
/* ---------- comparison with the values printed in the catalogue (made by catcheck40.js) ----------
   n = entries compared, bad = [equation, symbol, printed, corrected]; an empty "printed" means the catalogue leaves it out. */
const CMP = (() => { const N = {"mcar":12,"mcyl":2,"msph":6,"rind":15,"schw":27,"siso":28,"krus":34,"tort":27,"stri":27,"erns":29,"kott":21,"rn":21,"jnw":18,"frw1":25,"frw2":25,"frwc":24,"frwf":24,"frwo":24,"kasn":25,"beka":12,"oso":31,"osi":24,"dss":24,"dscf":25,"dsst":21,"dslr":24,"dsca":18,"bess":14,"plan":14,"eins":14,"mono":11,"worm":12,"mrot":17,"sisc":21,"ef":29,"pg":34,"isr":31,"kerr":20,"tnut":15,"suld":31,"godl":16,"gods":16,"alcu":18,"sstr":15}, s2 = '\\sin^2\\vartheta', M = 'M_{*}';
  const m = '(r-2' + M + ')', X = '\\left(1-B_{*}^2r^2\\sin^2\\vartheta\\right)', k = (a, b, c) => '\\frac{16}{r^6H^8}\\bigl[\\,3B_{*}^8r^8(4r^2-18M_{*}r+21M_{*}^2)\\sin^8\\vartheta+2B_{*}^4r^4(31M_{*}^2-37M_{*}r-24B_{*}^2r^4\\cos^2\\vartheta+42B_{*}^2M_{*}r^3\\cos^2\\vartheta+10r^2+6B_{*}^4r^6\\cos^4\\vartheta)' + a + '+2B_{*}^2r^2(-3M_{*}r+20B_{*}^2r^4\\cos^2\\vartheta+6M_{*}^2-46B_{*}^2M_{*}r^3\\cos^2\\vartheta-12B_{*}^4r^6\\cos^4\\vartheta)' + b + '-6B_{*}^6r^6(6B_{*}^2M_{*}r^3\\cos^2\\vartheta+4r^2-4B_{*}^2r^4\\cos^2\\vartheta+18M_{*}^2-17M_{*}r)' + c + '+20B_{*}^4r^6\\cos^4\\vartheta+12B_{*}^2M_{*}r^3\\cos^2\\vartheta+3M_{*}^2\\bigr]', S = (n) => '\\sin^{' + n + '}\\vartheta';
  const J = (e, t) => '-\\frac{r_s\\left[2\\gamma_{*}^2r-r_s(\\gamma_{*}+1)\\right]' + t + '}{4\\gamma_{*}^2r^2\\alpha^{\\gamma_{*}' + e + '}}', f4 = (z) => '-\\frac{\\sin^2\\vartheta}{H^4' + m + '}\\bigl[B_{*}^4r^4(4r-9M_{*})\\sin^4\\vartheta+2B_{*}^2r^2(8M_{*}-4r' + z + ')\\sin^2\\vartheta+2' + X + 'B_{*}^2r^3\\cos^2\\vartheta+M_{*}\\bigr]';
  const bad = {
    siso: ['', ['2.2.27', 'K', '\\frac{192\\,r_s^2}{\\rho^6(1+\\rho_s/\\rho)^{12}}', '\\frac{192\\,\\rho_s^2}{\\rho^6(1+\\rho_s/\\rho)^{12}}']],
    krus: ['', ['2.2.50d', '\\Gamma^{\\bar X}_{\\vartheta\\vartheta}', '\\frac{r}{2r_s}\\bar X', '-\\frac{r}{2r_s}\\bar X'], ['2.2.50e', '\\Gamma^{\\bar X}_{\\varphi\\varphi}', '\\frac{r}{2r_s}\\bar X\\sin^2\\vartheta', '-\\frac{r}{2r_s}\\bar X\\sin^2\\vartheta'], ['', '\\Gamma^{\\varphi}_{T\\varphi}', '', '-\\frac{2r_s^2T}{r^2}e^{-r/r_s}'], ['', '\\Gamma^{\\varphi}_{\\bar X\\varphi}', '', '\\frac{2r_s^2\\bar X}{r^2}e^{-r/r_s}']],
    tort: ['', ['2.2.57b', '\\Gamma^{\\vartheta}_{\\rho\\vartheta}=\\Gamma^{\\varphi}_{\\rho\\varphi}', '\\frac1r-\\frac1{r_s}', '\\frac1r-\\frac{r_s}{r^2}', 2]],
    bess: ['', ['2.6.4a', '\\Gamma^{z}_{tz}', '-\\frac{\\partial U}{\\partial t}', '\\frac{\\partial U}{\\partial t}']],
    frwo: ['', ['2.9.45b', 'R_{\\varphi\\varphi}', '\\sin^2\\vartheta\\,\\sin^2\\psi\\left[a\\ddot a+2(\\dot a^2-1)\\right]', '\\sin^2\\vartheta\\,\\sinh^2\\psi\\left[a\\ddot a+2(\\dot a^2-1)\\right]']],
    jnw: ['\\alpha=1-\\frac{r_s}{\\gamma_{*}r}', ['2.12.2a', '\\Gamma^{t}_{tr}=-\\Gamma^{r}_{rr}', '\\frac{r_s}{2\\gamma_{*}r^2\\alpha}', '\\frac{r_s}{2r^2\\alpha}', 2], ['2.12.3b', 'R_{r\\vartheta r\\vartheta}', J('-1', ''), J('+1', '')], ['2.12.3c', 'R_{r\\varphi r\\varphi}', J('-1', s2), J('+1', s2)]],
    erns: ['H=1+B_{*}^2r^2\\sin^2\\vartheta', ['2.8.2e', '\\Gamma^{r}_{\\vartheta\\vartheta}', '\\frac{(3B_{*}^2r^2\\sin^2\\vartheta+1)' + m + '}{H}', '-\\frac{(3B_{*}^2r^2\\sin^2\\vartheta+1)' + m + '}{H}'], ['2.8.2g', '\\Gamma^{r}_{\\varphi\\varphi}', '\\frac{' + m + X + s2 + '}{H^5}', '-\\frac{' + m + X + s2 + '}{H^5}'], ['2.8.2h', '\\Gamma^{\\vartheta}_{\\varphi\\varphi}', '\\frac{' + X + '\\sin\\vartheta\\cos\\vartheta}{H^5}', '-\\frac{' + X + '\\sin\\vartheta\\cos\\vartheta}{H^5}'],
      ['2.8.3b', 'R_{trt\\vartheta}', '2B_{*}^2\\sin\\vartheta\\cos\\vartheta\\left[3B_{*}^2r^2\\sin^2\\vartheta\\,(2M_{*}-3r)+r-2M_{*}\\right]', '2B_{*}^2\\sin\\vartheta\\cos\\vartheta\\left[3B_{*}^2r^2\\sin^2\\vartheta\\,(2M_{*}-r)+r-2M_{*}\\right]'], ['2.8.3f', 'R_{r\\varphi r\\varphi}', f4('\\vartheta'), f4('')],
      ['2.8.4a', 'R_{tt}', '\\frac{4B_{*}^2' + m + '(r+2M_{*}\\sin^2\\vartheta)}{r^2H^2}', '\\frac{4B_{*}^2' + m + '(r-2M_{*}\\sin^2\\vartheta)}{r^2H^2}'], ['2.8.4b', 'R_{\\vartheta\\vartheta}', '\\frac{4B_{*}^2r\\left[r\\cos^2\\vartheta+' + m + s2 + '\\right]}{H^2}', '\\frac{4B_{*}^2r\\left[r\\cos^2\\vartheta-' + m + s2 + '\\right]}{H^2}'], ['2.8.4c', 'R_{\\varphi\\varphi}', '\\frac{4B_{*}^2r\\sin^2\\vartheta\\,(r+2M_{*}\\sin^2\\vartheta)}{H^6}', '\\frac{4B_{*}^2r\\sin^2\\vartheta\\,(r-2M_{*}\\sin^2\\vartheta)}{H^6}'], ['2.8.5b', 'K', k(S(6), S(4), ''), k(S(4), S(2), S(6))]],
    isr: ['', ['2.2.76c', '\\Gamma^{\\varphi}_{y\\varphi}', '\\Gamma^{\\varphi}_{x\\varphi}=\\frac{x}{1+xy}', '\\Gamma^{\\varphi}_{y\\varphi}=\\frac{x}{1+xy}']],
    alcu: ['', ['2.3.4b', '\\Gamma^{x}_{tt}', 'f^3f_xv^4-ff_xv^2-f_tv', 'f^3f_xv^4-ff_xv^2-f_tv-f\\dot v']],
    godl: ['', ['2.10.2b', '\\Gamma^{r}_{t\\varphi}', '\\frac{r}{\\sqrt2\\,a_{*}}\\left[1+\\left(\\frac{r}{2a_{*}}\\right)\\right]^2', '\\frac{r}{\\sqrt2\\,a_{*}}\\left[1+\\left(\\frac{r}{2a_{*}}\\right)^2\\right]'], ['2.10.2d', '\\Gamma^{r}_{\\varphi\\varphi}', 'r\\left[1+\\left(\\frac{r}{2a_{*}}\\right)^2\\right]\\left[1-\\frac12\\left(\\frac{r}{a_{*}}\\right)^2\\right]', '-r\\left[1+\\left(\\frac{r}{2a_{*}}\\right)^2\\right]\\left[1-\\frac12\\left(\\frac{r}{a_{*}}\\right)^2\\right]'], ['2.10.3b', 'R_{t\\varphi t\\varphi}', '\\frac{r^2}{2a_{*}^2}\\frac{1}{1+[r/(2a_{*})]^2}', '\\frac{r^2}{2a_{*}^2}\\left(1+[r/(2a_{*})]^2\\right)']],
    tnut: ['', ['2.24.2a', '\\Gamma^{t}_{t\\vartheta}', '-2\\ell_{*}^2\\cos\\vartheta\\,\\frac{\\Delta}{\\Sigma^2}', '-2\\ell_{*}^2\\cot\\vartheta\\,\\frac{\\Delta}{\\Sigma^2}']],
    suld: ['', ['2.23.3b', 'R_{t\\vartheta t\\vartheta}\\text{ (printed as }R_{r\\vartheta t\\vartheta})', '-\\frac{t^2}{r^2}\\left(2r^4+16M_{*}^2r^2+4M_{*}tr^2-4M_{*}^2r^2t+M_{*}t^2r-2M_{*}^2t^2\\right)', '-\\frac{t^2}{r^2}\\left(2r^4+16M_{*}^2r^2+4M_{*}tr^2-4M_{*}^2rt+M_{*}t^2r-2M_{*}^2t^2\\right)'], ['2.23.3d', 'R_{t\\varphi t\\varphi}\\text{ (printed as }R_{r\\varphi t\\varphi})', '-\\frac{t^2\\sin^2\\vartheta}{r^2}\\left(2r^4+16M_{*}^2r^2+4M_{*}tr^2-4M_{*}^2r^2t+M_{*}t^2r-2M_{*}^2t^2\\right)', '-\\frac{t^2\\sin^2\\vartheta}{r^2}\\left(2r^4+16M_{*}^2r^2+4M_{*}tr^2-4M_{*}^2rt+M_{*}t^2r-2M_{*}^2t^2\\right)'], ['2.23.3f', 'R_{r\\vartheta r\\vartheta}', '-\\frac{t^2}{r^2}\\left(4r^4+16M_{*}r^4-4M_{*}^2tr+16M_{*}^2r^2-2M_{*}^2t^2-M_{*}t^2r\\right)', '-\\frac{t^2}{r^2}\\left(4r^4+16M_{*}r^3-4M_{*}^2tr+16M_{*}^2r^2-2M_{*}^2t^2-M_{*}t^2r\\right)'], ['2.23.3g', 'R_{r\\varphi r\\varphi}', '-\\frac{t^2\\sin^2\\vartheta}{r^2}\\left(4r^4+16M_{*}r^4-4M_{*}^2tr+16M_{*}^2r^2-2M_{*}^2t^2-M_{*}t^2r\\right)', '-\\frac{t^2\\sin^2\\vartheta}{r^2}\\left(4r^4+16M_{*}r^3-4M_{*}^2tr+16M_{*}^2r^2-2M_{*}^2t^2-M_{*}t^2r\\right)']],
  };
  const SG = { suld: '(+−−−)' };
  return (key) => ({ sig: SG[key] || '(−+++)', n: N[key] || 0, def: bad[key] ? bad[key][0] : '', bad: bad[key] ? bad[key].slice(1) : [] }); })();
const catDeps = (M) => I4.filter((i) => (M.m ? Object.values(M.m) : M.g).some((x) => !DX(i, x).zero));
function catInfo(key, s) { // text of the metric for the page
  const e = CAT[key] || CAT.schw, M = e.get(), X = M.x, S2 = X[2] === '\\vartheta' && sinT(M), sg = (i) => (i === 0 ? s < 0 : s > 0) ? (i ? '+' : '') : '-', t = [];
  const cf = (i) => { if (M.tx && M.tx[i]) return M.tx[i]; const x = M.raw[i]; if (isNum(x) && qs(isNum(x)) === '1') return ''; const y = texF(x), one = factored(x); return (one.P.single || one.fac.length ? y.replace(/^\\frac\{(\d+)\}\{\\left\((.*)\\right\)\}$/, '\\frac{$1}{$2}') : '\\left(' + y + '\\right)') + '\\,'; };
  CTX = true; try { if (M.tl) M.tl.forEach(([g, y], i) => { const p = (g === '+') === (s > 0); t.push((p ? (i ? '+' : '') : '-') + y); }); else for (let i = 0; i < 4; i++) { if (i === 2 && S2) { t.push(sg(2) + cf(2) + '\\left(\\mathrm d\\vartheta^2+\\sin^2\\vartheta\\,\\mathrm d\\varphi^2\\right)'); break; } t.push(sg(i) + (M.tx && M.tx[i] && M.tx[i][0] === '=' ? M.tx[i].slice(1) : cf(i) + '\\mathrm d' + X[i] + '^2')); } } finally { CTX = false; }
  const dep = catDeps(M), def = dep.filter((i) => X[i] !== '\\vartheta'); return { key: e.key, name: e.name, sec: e.sec, note: e.note, x: X, tex: '\\mathrm ds^2=' + t.join(''), dep, def: def.length ? def : [0], cart: !X.includes('\\varphi') };
}
const sinT = (M) => { if (M.g[3].zero || M.m && Object.keys(M.m).some((k) => k[1] === '3' && k !== '33')) return null; let S = null; for (const m of M.g[3].t.values()) for (const [a] of m.f) if (a.tex === '\\sin \\vartheta') S = a; return S && simp(sub(M.g[3], mul(M.g[2], A(S, num(2))))).zero ? A(S, num(2)) : null; };
function presentCat(o) {
  deadline = Date.now() + (o.limit || 20000); const t0 = Date.now(), e = CAT[o.cat] || CAT.schw, M = e.get(); let syms = []; TAKEN.cat = [...M.x, ...(M.own || [])]; PRIME = false; NORM = M.norm; CTX = true; MEMO = new Map();
  try {
    const ast = parse(o.tex), defs = defsOf(o.defs); syms = symbols(ast, defs, o.over || {}, 'cat'); const open = syms.filter((x) => x.kind === 'ask' || x.kind === 'bad'); if (open.length) throw new Fail('symbol', 'Tell the app what ' + open.map((x) => x.name).join(', ') + ' means.');
    const dep = Array.isArray(o.dep) ? o.dep : catInfo(e.key, 1).def, r = equations(o, M, ast, syms, defs, dep), g = r.geo, X = M.x, sj = (...i) => i.map((k) => X[k]).join(' '); r.vec1 = syms.some((x) => x.kind === 'fs' && x.name === 'F');
    const res = r.id.some((x) => !x.zero), chr = [], rie = [], ric = [];
    for (const a of I4) for (const b of I4) for (let c = b; c < 4; c++) { const y = simp(g.Gam[a][b][c]); if (!y.zero) chr.push(['\\Gamma^{' + X[a] + '}_{' + sj(b, c) + '}', texF(y)]); }
    const lw = g.low(); for (const a of I4) for (let b = a + 1; b < 4; b++) for (let c = a; c < 4; c++) for (let d = c + 1; d < 4; d++) { if (c === a && d < b) continue; const y = simp(lw[a * 64 + b * 16 + c * 4 + d]); if (!y.zero) rie.push(['R_{' + sj(a, b, c, d) + '}', texF(y)]); }
    for (const a of I4) for (let b = a; b < 4; b++) { const y = simp(g.ric()[a][b]); if (!y.zero) ric.push(['R_{' + sj(a, b) + '}', texF(y)]); }
    const c = catCheck(M, r), s2 = sinT(M), e2 = (i) => r.E.find((x) => x.i === i && x.j === i).e, same = !!s2 && !e2(2).zero && simp(sub(e2(3), mul(s2, e2(2)))).zero;
    return { ok: true, cat: { ...catInfo(e.key, o.s), cmp: CMP(e.key), same, dep, A: M.A && r.vec1 ? 'A_t=' + tex(M.A[0]) : '', status: c.status, cond: c.cond.map(texGroup), fixed: r.F.filter((f) => f.sc).map((f) => f.q), vec: r.F.some((f) => !f.sc),
      E: r.E.map((x) => ({ n: sj(x.i, x.j), tex: texF(x.e), zero: x.e.zero })), F: r.F.map((x) => ({ q: x.q, tex: texF(x.e), zero: x.e.zero })), id: !res, idt: res ? r.id.map((x, i) => [X[i], texF(x)]).filter((x) => x[1] !== '0') : [], chr, rie, ric, R: texF(g.scal()), R2: texF(g.ric2()), K: texF(g.krt()) }, syms: syms.map(plain), hasMeasure: hasDet(ast), ms: Date.now() - t0 };
  } catch (z) { if (!z.kind) return { ok: false, kind: 'bug', msg: String(z.message || z), syms: syms.map(plain) }; if (!syms.length) try { syms = symbols(parse(o.tex), defsOf(o.defs), o.over || {}, 'cat'); } catch (y) { /* unreadable input */ } return { ok: false, kind: z.kind, msg: z.message, syms: syms.map(plain) }; } finally { deadline = Infinity; NORM = false; CTX = false; MEMO = null; }
}
/* ---------- SymPy text, for an independent check ---------- */
const pyName = (q) => q.replace(/\\(mathcal|mathrm|hat|tilde|bar|rm|text)/g, '$1_').replace(/\\/g, '').replace(/[^A-Za-z0-9]+/g, '_').replace(/_+$/, '').replace(/^(lambda)$/, 'lam').replace(/^([NSEIOQ])$/, '$1_').replace(/^gamma$/, 'gam').replace(/^beta$/, 'bet').replace(/^zeta$/, 'zet');
function py(x) {
  const pa = (a) => a.t === 'exp' ? 'E' : a.t === 'num' ? 'Integer(' + a.v + ')' : a.t === 'sym' ? pyName(a.n) : a.t === 'var' ? (a.n ? 'diff(' + pyName(a.q) + ',' + (['u', 'w', '\\varrho'].includes(a.q) || PRIME ? 'r' : 't') + ',' + a.n + ')' : pyName(a.q)) : a.t === 'bf' ? (a.name === 'ln' ? 'log' : a.name) + '(' + py(a.a[0]) + ')' : a.t === 'sum' ? '(' + py(a.x) + ')' : 'fd("' + pyName(a.name) + '",(' + a.d.join(',') + ',),' + a.a.map(py).join(',') + ')';
  if (x.zero) return '0'; return [...x.t.values()].map((m) => 'Rational(' + m.c.n + ',' + m.c.d + ')' + m.f.map(([a, e]) => a.t === 'exp' ? '*exp(' + py(e) + ')' : '*' + pa(a) + '**(' + py(e) + ')').join('')).join(' + ');
}
/* ---------- results as plain text, ready for the page ---------- */
function shear(x) { // use the shear scalar where it shortens the expression
  const b1 = V('\\beta_1', 1), b2 = V('\\beta_2', 1), S2 = powInt(v('\\sigma_{\\rm sh}'), 2); let y = ZERO, hit = false;
  for (const m of x.t.values()) { const e = (b) => { const p = m.f.find(([a]) => a === b); const n = p && isNum(p[1]); return n && n.d === 1n ? n.n : 0n; }; if (e(b1) > 0n && e(b2) > 0n) { hit = true; y = add(y, mul(mono(m.c, m.f), invMono(Q1, [[b1, ONE], [b2, ONE]].sort((p, q) => cmp(p[0], q[0]))), sub(sub(S2, powInt(A(b1), 2)), powInt(A(b2), 2)))); } else y = add(y, mono(m.c, m.f)); }
  return hit && y.t.size < x.t.size ? y : x;
}
function present(o) {
  if (o.bg === 'cat') return presentCat(o);
  let r; try { r = derive(o); } catch (e) { if (!e.kind) { return { ok: false, kind: 'bug', msg: String(e.message || e), syms: [] }; } let syms = []; try { syms = symbols(parse(o.tex), defsOf(o.defs), o.over || {}, o.bg); } catch (z) { /* unreadable input */ } return { ok: false, kind: e.kind, msg: e.message, syms: syms.map(plain) }; }
  const sph = r.geo.sph, unit = r.inv && o.unit !== false, Hon = !sph && o.hub !== false; let usedShear = false; PRIME = !!sph; const unitN = sph ? areal : unitN_;
  const pretty = (x, z = true) => { let y = unit ? unitN(x) : x; if (Hon) y = hubble(y); if (z) y = tidy(y); const w = Hon ? shear(y) : y; if (w !== y) usedShear = true; let t = texGroup(w); if (z && t[0] === '-') t = texGroup(neg(w)); return t; };
  const D = (k) => k === 0 ? '' : k === 1 ? '\\frac{\\mathrm d}{\\mathrm d' + (sph ? 'r' : 't') + '}' : '\\frac{\\mathrm d^{' + k + '}}{\\mathrm d' + (sph ? 'r' : 't') + '^{' + k + '}}';
  const eqs = r.eqs.map((e) => ({ q: e.q, tex: e.zero ? '0' : pretty(r.comb[e.q] || e.e), combined: !!r.comb[e.q] && !e.zero, zero: e.zero, impossible: e.impossible, constraint: e.constraint, err: e.check.err, ok: e.check.ok,
    steps: e.parts.map((p) => ({ k: p.k, lhs: '\\frac{\\partial L}{\\partial ' + deco(e.q, p.k) + '}', rhs: texGroup(p.raw), sign: p.k % 2 ? '-' : '+', op: D(p.k) })), raw: pretty(e.e) }));
  const L = texGroup(r.L), Rt = (() => { let y = unit ? unitN(r.R) : r.R; if (Hon) y = shear(hubble(y)); return texGroup(y); })();
  const g = r.syms.some((x) => x.kind === 'det') || /\(-?g\)/.test(L);
  const names = r.eqs.map((e) => [e.q, deco(e.q, 0)]); const known = sph && o.known ? knownCheck(r, o.known) : null;
  return { ok: true, sph: !!sph, known, names, syms: r.syms.map(plain), eqs, L, R: Rt, usesR: r.syms.some((x) => x.kind === 'ricci'), K: r.inv ? null : texGroup(r.K), Kpure: r.K.t.size, inv: r.inv, unit, hub: Hon, shear: usedShear, vectors: r.vectors, ms: r.ms, usesG: g, phi: r.phi, py: pyScript(r, o), hasMeasure: hasDet(r.ast) };
}
const plain = (o) => ({ id: o.id, name: o.name, rank: o.rank, kind: o.kind, what: o.what, why: o.why, st: o.st, ch: o.ch, fun: o.fun });
const hasDet = (n) => n.t === 'absg' || (n.t === 'sym' && n.name === 'g' && !n.ix.length) || kids(n).some(hasDet);
function pyScript(r, o) {
  const X = r.geo.sph ? 'r' : 't';
  const S = new Set(), F = new Map(); const see = (x) => walk(x, (a) => { if (a.t === 'sym') S.add(a.n); if (a.t === 'fun') F.set(a.name, a.a.length); }); see(r.L); r.eqs.forEach((e) => see(e.e));
  const q = r.qs.map(pyName), fl = (x) => x.toFixed(2);
  return ['# Action workbench: independent check with SymPy', '# Action: ' + o.tex.replace(/\s+/g, ' '), '# Background: ' + ({ flrw: 'flat FLRW', bianchi: 'Bianchi I', sph: 'static spherical, ds^2 = -u dt^2 + dr^2/w + varrho^2 dOmega^2' }[o.bg]) + ', signature ' + (o.s > 0 ? '(-,+,+,+)' : '(+,-,-,-)') + ', Ricci sign ' + (o.c > 0 ? '+' : '-'),
    'from sympy import *', X + ' = symbols("' + X + '")', ...(S.size ? [[...S].map(pyName).join(', ') + (S.size === 1 ? ' = symbols("' : ' = symbols("') + [...S].map(pyName).join(' ') + '", positive=True)'] : []), ...q.map((n) => n + ' = Function("' + n + '", positive=True)(' + X + ')'),
    ...(F.size ? ['# Free functions are replaced by test functions, which avoids Subs() objects', 'rate = {' + [...F].map(([n, k]) => '"' + pyName(n) + '": (' + Array.from({ length: k }, (_, i) => 'Rational(' + (7 + 6 * i) + ',100)').join(', ') + ',)').join(', ') + '}', 'def fd(name, orders, *args):', '    out = exp(sum(r*x for r, x in zip(rate[name], args)))', '    for r, k in zip(rate[name], orders): out *= r**k', '    return out'] : []),
    'L = ' + py(r.L), 'eqs = {', ...r.eqs.map((e) => '  ' + pyName(e.q) + ': ' + py(e.e) + ','), '}',
    'trial = {' + q.map((n, i) => n + ': ' + (['N_', 'a', 'u', 'w', 'varrho'].includes(n) ? '1.2' : '0.4') + ' + ' + fl(.31 + .07 * i) + '*' + X + ' + ' + fl(.17 - .02 * i) + '*' + X + '**2 + ' + fl(.05 + .01 * i) + '*sin(2*' + X + ')').join(', ') + '}', 'def value(e):', '    e = e.subs(trial).doit()', '    return N(e.subs({s: 0.7 + 0.13*i for i, s in enumerate(sorted(e.free_symbols - {' + X + '}, key=str))}).subs(' + X + ', 0.37))',
    'for q, e in eqs.items():', '    n = max([D.derivative_count for D in L.atoms(Derivative) if D.expr == q] or [0])', '    el = diff(L, q) + sum((-1)**k*diff(diff(L, diff(q, ' + X + ', k)), ' + X + ', k) for k in range(1, n+1))', '    a, b = value(el), value(sympify(e))', '    print(q, "OK" if abs(a-b) < 1e-8*(1+abs(a)) else "DIFFERS", a, b)'].join('\n');
}
const api = { ZERO, CMP, walk, setNorm: (x) => { NORM = x; }, LIB, CAT, catInfo, catGeo, simp, catEnv, equations, curvature, plug, clear, numZero_: numZero, setPrime: (x) => { PRIME = x; }, present, deco, hasDet, shear, parse, show, flip, symbols, derive, defsOf, tidy, hubble, unitN: unitN_, tex, texGroup, py, pyName, Fail, dt, sub, add, mul, neg, num, v, isNum, content, evalf, numZero, order, subst, E, IDX };
if (typeof importScripts === 'function') root.onmessage = (m) => { root.postMessage({ id: m.data.id, r: present(m.data.o) }); };
root.AW = api; if (typeof module !== 'undefined') module.exports = api;
})(typeof globalThis !== 'undefined' ? globalThis : this);

// Action workbench: the page. All calculation happens in engine.js, in a worker where possible.
{
const $ = (i) => document.getElementById(i), R = String.raw, esc = (s) => String(s).replace(/[&<>"']/g, (c) => '&#' + c.charCodeAt(0) + ';');
const K = (t, d = false) => { try { return window.katex ? katex.renderToString(t, { displayMode: d, throwOnError: true, strict: false, trust: false, maxExpand: 100000 }) : '<code>' + esc(t) + '</code>'; } catch (e) { return '<code>' + esc(t) + '</code>'; } };
const TP = [['TDiff scalar', R`\tfrac12 M^2\sqrt{-g}\,R+(-g)^{\alpha}\,X-\sqrt{-g}\,V(\phi)`], ['General relativity', R`\tfrac12 M^2\sqrt{-g}\,(R-2\Lambda)`], ['Scalar–tensor', R`\sqrt{-g}\,\left(\tfrac12F(\phi)\,R-\tfrac12(\partial\phi)^2-V(\phi)\right)`], ['f(R)', R`\tfrac12M^2\sqrt{-g}\,f(R)`], ['Proca', R`\sqrt{-g}\,\left(\tfrac12M^2R-\tfrac14F_{\mu\nu}F^{\mu\nu}-\tfrac12m^2A_\mu A^\mu\right)`], ['Gauss–Bonnet', R`\sqrt{-g}\,\left(\tfrac12M^2R+X+f(\phi)\,\mathcal{G}\right)`]];
const PAL = [[R`\sqrt{-g}`, R`\sqrt{-g}\,`], ['R', 'R'], [R`R_{\mu\nu}R^{\mu\nu}`, R`R_{\mu\nu}R^{\mu\nu}`], [R`\mathcal{G}`, R`\mathcal{G}`], ['X', 'X'], [R`(\partial\phi)^2`, R`(\partial\phi)^2`], [R`\Box\phi`, R`\Box\phi`], [R`\nabla_\mu\phi`, R`\nabla_\mu\phi`], [R`F_{\mu\nu}F^{\mu\nu}`, R`F_{\mu\nu}F^{\mu\nu}`], [R`V(\phi)`, R`V(\phi)`], [R`\tfrac ab`, R`\frac{1}{2}`], [R`(-g)^n`, R`(-g)^{n}`]];
let S = { tex: $('src').value, bg: 'bianchi', s: 1, c: 1, defs: [], over: {}, unit: true, hub: true, known: 'schw', cat: 'schw', dep: null, undo: null };
const hot = window.claude?.hot, KEY = 'action-workbench-1';
const keep = () => { try { localStorage.setItem(KEY, JSON.stringify({ ...S, undo: null })); } catch (e) { /* private mode */ } hot?.snapshot?.(() => S); };
const load = (d) => { if (d && typeof d.tex === 'string' && Array.isArray(d.defs)) S = { ...S, ...d }; };

/* ---------- running the engine ---------- */
let W = null, job = 0, timer = 0, last = null;
const makeWorker = () => { try { const w = new Worker('engine.js'); w.onmessage = (m) => { if (m.data.id === job) done(m.data.r); }; w.onerror = () => { if (W === w) { W = false; run(); } }; return w; } catch (e) { return false; } };
let waiting = false;
function run() {
  const id = ++job, o = { tex: S.tex, bg: S.bg, s: S.s, c: S.c, defs: S.defs, over: S.over, unit: S.unit, hub: S.hub, known: S.known, cat: S.cat, dep: S.dep, limit: W === false ? 8000 : S.bg === 'cat' ? 180000 : 60000 };
  if (waiting && W) { W.terminate(); W = null; } if (W === null) W = makeWorker();
  waiting = true; $('st').textContent = 'Calculating'; $('res').classList.add('busy'); setTimeout(() => { if (waiting && id === job) $('st').textContent = S.bg === 'cat' ? 'Still calculating. Long metrics such as Kerr can take a minute.' : 'Still calculating'; }, 4000);
  if (W) W.postMessage({ id, o }); else setTimeout(() => { if (id === job) done(AW.present(o)); }, 20);
}
const soon = () => { clearTimeout(timer); timer = setTimeout(run, 350); };
function done(r) { waiting = false; last = r; $('res').classList.remove('busy'); drawResult(r); drawSyms(r.syms); }

/* ---------- left side ---------- */
let good = '';
function preview() { const t = R`S=\int\mathrm d^4x\,\Big[` + S.tex.replace(/^[^=]*=\s*(\\int\s*(\\mathrm\{d\}|d)\^\{?4\}?x)?/, '') + R`\Big]`; try { $('pv').innerHTML = katex.renderToString(t, { displayMode: true, throwOnError: true, strict: false, trust: false }); good = $('pv').innerHTML; } catch (e) { $('pv').innerHTML = good || esc(S.tex); } }
function drawControls() {
  for (const [i, on] of [['sp', S.s > 0], ['sm', S.s < 0], ['cp', S.c > 0], ['cm', S.c < 0], ['bf', S.bg === 'flrw'], ['bb', S.bg === 'bianchi'], ['bs', S.bg === 'sph'], ['bc', S.bg === 'cat']]) $(i).setAttribute('aria-pressed', on);
  $('cat').hidden = $('dep').hidden = S.bg !== 'cat';
  if (S.bg === 'cat') { const c = AW.catInfo(S.cat, S.s), d = S.dep || c.def; $('ct').value = S.cat; $('met').innerHTML = K('\\displaystyle ' + c.tex);
    $('mtx').innerHTML = `${esc(c.note)} From Müller and Grave (2010), section ${c.sec}, with c = 1. A star marks a constant of the spacetime. ` + K(R`R_{\mu\nu}=${S.c > 0 ? '+' : '-'}\partial_\rho\Gamma^\rho_{\mu\nu}${S.c > 0 ? '-' : '+'}\cdots`) + '.';
    $('dep').innerHTML = `<p class="small" style="margin:10px 0 6px" id="dl">Your fields depend on</p><div class="row" role="group" aria-labelledby="dl">${c.x.map((x, i) => `<button data-i="${i}" aria-pressed="${d.includes(i)}" aria-label="${esc(x.replace(/\\/g, ''))}">${K(x)}</button>`).join('')}</div>`; return; }
  const a = S.s > 0 ? '-' : '', b = S.s > 0 ? '+' : '-';
  $('met').innerHTML = S.bg === 'sph' ? K(R`\mathrm ds^2=${a}u\,\mathrm dt^2${b}\frac{\mathrm dr^2}{w}${b}\varrho^2\left(\mathrm d\theta^2+\sin^2\!\theta\,\mathrm d\varphi^2\right)`) : K(R`\mathrm ds^2=${a}N^2\mathrm dt^2${b}a^2` + (S.bg === 'flrw' ? R`(\mathrm dx^2+\mathrm dy^2+\mathrm dz^2)` : R`\left(e^{2\beta_1}\mathrm dx^2+e^{2\beta_2}\mathrm dy^2+e^{2\beta_3}\mathrm dz^2\right)`));
  $('mtx').innerHTML = (S.bg === 'sph' ? 'All three functions depend on r. The radius ϱ(r) is set to r only after the variation, so no equation is lost. ' : (S.bg === 'flrw' ? '' : 'With β₃ = −β₁ − β₂. ') + 'The lapse N is kept until after the variation. ') + K(R`R_{\mu\nu}=${S.c > 0 ? '+' : '-'}\partial_\rho\Gamma^\rho_{\mu\nu}${S.c > 0 ? '-' : '+'}\cdots`) + '.';
}
const nice = (n) => n.length > 0 ? n : '?';
function drawSyms(list) {
  if (!list || !list.length) { if (!list) return; $('syms').innerHTML = '<p class="small">They appear here once the action can be read.</p>'; return; }
  const ix = (r) => r === 1 ? R`_\mu` : r === 2 ? R`_{\mu\nu}` : r === 4 ? R`_{\mu\nu\rho\sigma}` : '';
  const L = { scalar: 'Scalar field (vary it)', const: 'Constant', fs: 'Field strength of a vector', define: 'I will define it' };
  $('syms').innerHTML = list.map((o, i) => `<div class="sy"><span>${K(o.name + (o.fun ? '(' + o.fun.join(',') + ')' : ix(o.rank)))}</span><span>${esc(o.what)}</span><span class="tag ${o.st === 'ask' ? 'warn' : 'good'}">${o.st === 'ask' ? 'Please check' : 'Clear'}</span><span class="small">${esc(o.kind === 'kin' ? 'X = ' + (S.s > 0 ? '−' : '+') + '½(∂φ)², which is ' + (S.bg === 'cat' ? 'positive for a field that depends on time only.' : (S.bg === 'sph' ? '−½wφ′²' : 'φ̇²/2N²') + ' here.') : o.why)}</span>${o.ch && o.st !== 'ask' && !S.over[o.id] ? `<button class="lnk" data-ed="${i}">Change</button>` : ''}${o.ch ? `<select${o.st !== 'ask' && !S.over[o.id] ? ' hidden' : ''} id="sy${i}" data-id="${esc(o.id)}" data-n="${esc(o.name)}" data-r="${o.rank}" aria-label="Meaning of ${esc(o.name)}">${(o.kind === 'ask' || o.kind === 'bad' ? ['<option value="">Choose what it is</option>'] : []).concat(o.ch.map((c) => `<option value="${c}"${c === o.kind ? ' selected' : ''}>${L[c]}</option>`)).join('')}</select>` : ''}</div>`).join('');
}
$('syms').addEventListener('click', (e) => { const i = e.target.dataset.ed; if (i !== undefined) { e.target.hidden = true; $('sy' + i).hidden = false; $('sy' + i).focus(); } });
$('syms').addEventListener('change', (e) => { const d = e.target.dataset, v = e.target.value; if (!d.id || !v) return; if (v === 'define') { const r = +d.r, l = ['\\mu', '\\nu', '\\rho', '\\sigma'].slice(0, r).join(''); S.defs.push(d.n + (r ? '_{' + l + '}' : '') + '='); drawDefs(); $('df' + (S.defs.length - 1)).focus(); } else S.over = { ...S.over, [d.id]: v }; keep(); run(); });
function drawDefs() { $('defs').innerHTML = S.defs.map((d, i) => `<div><div class="df"><input id="df${i}" aria-label="Definition ${i + 1} in LaTeX" value="${esc(d)}" spellcheck="false" autocapitalize="off"><button data-del="${i}" aria-label="Remove definition ${i + 1}">Remove</button></div><div class="x" id="dp${i}"></div></div>`).join(''); S.defs.forEach((d, i) => { $('dp' + i).innerHTML = d.trim() ? K(d) : ''; }); }
$('defs').addEventListener('input', (e) => { const i = +e.target.id.slice(2); S.defs[i] = e.target.value; $('dp' + i).innerHTML = K(e.target.value); keep(); soon(); });
$('defs').addEventListener('click', (e) => { const i = e.target.dataset.del; if (i !== undefined) { S.defs.splice(+i, 1); drawDefs(); keep(); run(); } });
$('ad').onclick = () => { S.defs.push(R`K_{\mu\nu}=\nabla_\mu\nabla_\nu\phi-\tfrac14g_{\mu\nu}\Box\phi`); drawDefs(); keep(); run(); $('df' + (S.defs.length - 1)).focus(); };
function setTex(t, note) { S.tex = t; $('src').value = t; if (!note) $('msg').innerHTML = ''; preview(); keep(); run(); }
$('src').addEventListener('input', () => { S.tex = $('src').value; S.undo = null; $('msg').innerHTML = ''; preview(); keep(); soon(); });
const conv = (t, fs, fc) => AW.show(AW.flip(AW.parse(t), fs, fc));
$('tp').innerHTML = TP.map((t, i) => `<button data-i="${i}">${t[0]}</button>`).join('');
$('tp').onclick = (e) => { const i = e.target.dataset.i; if (i === undefined) return; S.over = {}; S.undo = null; setTex(S.s > 0 && S.c > 0 ? TP[i][1] : conv(TP[i][1], S.s, S.c)); };
$('pal').innerHTML = PAL.map((p, i) => `<button data-i="${i}" aria-label="Insert ${esc(p[1])}">${esc(p[0])}</button>`).join('');
$('pal').onclick = (e) => { const b = e.target.closest('button'); if (!b) return; const el = $('src'), t = PAL[b.dataset.i][1], a = el.selectionStart ?? el.value.length, z = el.selectionEnd ?? a; el.setRangeText(t, a, z, 'end'); el.focus(); el.dispatchEvent(new Event('input', { bubbles: true })); };
$('bf').onclick = () => { S.bg = 'flrw'; drawControls(); keep(); run(); }; $('bc').onclick = () => { S.bg = 'cat'; drawControls(); keep(); run(); };
{ const G = new Map(); for (const e of Object.values(AW.CAT)) { if (!G.has(e.group)) G.set(e.group, []); G.get(e.group).push(e); } $('ct').innerHTML = [...G].map(([g, l]) => `<optgroup label="${esc(g)}">${l.map((e) => `<option value="${e.key}">${esc(e.name)}</option>`).join('')}</optgroup>`).join(''); }
$('ct').onchange = () => { S.cat = $('ct').value; S.dep = null; drawControls(); keep(); run(); };
$('dep').onclick = (e) => { const b = e.target.closest('button'); if (!b) return; const i = +b.dataset.i, d = S.dep || AW.catInfo(S.cat, 1).def; S.dep = d.includes(i) ? d.filter((x) => x !== i) : [...d, i].sort(); drawControls(); keep(); run(); const n = $('dep').querySelector(`[data-i="${i}"]`); if (n) n.focus(); };
$('bs').onclick = () => { S.bg = 'sph'; drawControls(); keep(); run(); }; $('bb').onclick = () => { S.bg = 'bianchi'; drawControls(); keep(); run(); };
function sign(s, c) {
  if (s === S.s && c === S.c) return; const fs = s * S.s, fc = c * S.c, old = { tex: S.tex, defs: S.defs.slice() };
  S.s = s; S.c = c; drawControls();
  try { const t = conv(S.tex, fs, fc), d = S.defs.map((x) => { const i = x.indexOf('='); return i < 0 || !x.slice(i + 1).trim() ? x : x.slice(0, i + 1) + conv(x.slice(i + 1), fs, fc); }); S.defs = d; S.undo = old; drawDefs();
    $('msg').innerHTML = '<div class="note">Your action was rewritten for the new signs, so the physics is the same. <button id="un" style="margin-top:8px">Keep my text instead: it already used these signs</button></div>'; setTex(t, true); $('un').onclick = () => { S.defs = S.undo.defs; drawDefs(); setTex(S.undo.tex); };
  } catch (e) { $('msg').innerHTML = '<div class="note warn">The action could not be converted, because it cannot be read yet. Your text was kept.</div>'; keep(); run(); }
}
$('sp').onclick = () => sign(1, S.c); $('sm').onclick = () => sign(-1, S.c); $('cp').onclick = () => sign(S.s, 1); $('cm').onclick = () => sign(S.s, -1);

/* ---------- results ---------- */
const TITLE = { syntax: 'Cannot read this yet', index: 'The indices do not fit', angle: 'Not allowed on this background', symbol: 'One answer is needed', nonlocal: 'Not in this version', fermion: 'Not in this version', time: 'Stopped before the end', empty: 'Nothing to derive', math: 'The calculation is undefined', bug: 'Something went wrong in the app' };
const HINT = { nonlocal: 'Write a local form with an extra scalar field instead.', fermion: 'Only scalars, vectors and tensors built from them are supported.', time: 'Try the simpler background, or split the action into parts.', symbol: '<a href="#meaning" style="color:inherit">Go to the symbols</a>', bug: 'Please report this action, so that it can be fixed.' };
const qt = (q) => AW.deco(q, 0);
const LIBN = Object.entries(AW.LIB).map(([k, v]) => [k, v[0]]);
function knownCard(k) {
  const dy = k.y === 'r^{2}' ? 'r^2' : '\\left(' + k.y + '\\right)', a = S.s > 0 ? '-' : '', b = S.s > 0 ? '+' : '-';
  const rest = k.fields.length ? ' ' + k.fields.map((f) => K(AW.deco(f, 0))).join(', ') + (k.fields.length > 1 ? ' are' : ' is') + ' taken as constant' + (k.A ? '' : '') + '.' : '';
  const verdict = k.status === 'yes' ? ['good', 'It solves your equations.' ] : k.status === 'if' ? ['', 'It solves your equations if ' + (k.cond.length > 1 ? 'all of these hold:' : 'this holds:')] : ['warn', 'It does not solve your equations.'];
  return `<div class="card"><h3>Test a known spacetime</h3><div class="row" style="margin:10px 0"><label for="kn" class="small">Spacetime</label><select id="kn">${LIBN.map(([i, n]) => `<option value="${i}"${i === k.key ? ' selected' : ''}>${esc(n)}</option>`).join('')}</select></div><div class="x lg">${K('\\displaystyle\\mathrm ds^2=' + a + (k.u === '1' ? '' : '\\left(' + k.u + '\\right)') + '\\mathrm dt^2' + b + (k.w === '1' ? '\\mathrm dr^2' : '\\frac{\\mathrm dr^2}{' + k.w + '}') + b + dy + '\\,\\mathrm d\\Omega^2')}</div>${k.A ? `<div class="x">${K('A_0=' + k.A)}</div>` : ''}<div class="note ${verdict[0]}"><b>${verdict[1]}</b>${k.status === 'if' ? k.cond.map((c) => `<div class="x lg">${K('\\displaystyle ' + c + '=0')}</div>`).join('') : ''}${rest}</div><div class="x" style="margin-top:10px">${K('R=' + (S.s * S.c < 0 && k.R !== '0' ? '-\\left(' + k.R + '\\right)' : k.R))}</div><div class="x">${K('R_{\\mu\\nu\\rho\\sigma}R^{\\mu\\nu\\rho\\sigma}=' + k.K)}</div><p class="small">Metric from Müller and Grave, Catalogue of Spacetimes (2010), section ${k.sec}, with c = 1. The symbols r_s, ρQ², Λ∗, k and b₀, and the mass scales M and κ, are taken as not zero, and a star marks a constant of the solution.</p></div>`;
}
const nBad = (c) => c.cmp.bad.reduce((s, b) => s + (b[4] || 1), 0);
function cmpNote(c) { // agreement with the values printed in the catalogue
  const q = c.cmp, n = nBad(c); if (!q.n) return '<p class="small">The catalogue prints only the metric here, so there are no curvature values to compare.</p>';
  if (!n) return `<p class="small"><span class="good tag">Agrees with the catalogue</span> All ${q.n} printed entries were compared.</p>`;
  return `<details><summary>${q.n - n} of ${q.n} entries agree with the catalogue</summary><p class="small">The other ${n === 1 ? 'one looks like a misprint' : n + ' look like misprints or omissions'} in the catalogue. A separate calculation gives the corrected values below${q.def ? ', with ' + K(q.def) : ''}. They are for signature ${q.sig}, Ricci sign + and c = 1.</p>${q.bad.map(([e, s, p, w]) => `<div class="eq"><div class="top"><span>${K(s)}${e ? ', equation ' + e : ''}</span></div><div class="small">${p ? 'Printed' : 'Not printed'}</div>${p ? `<div class="m x">${K('\\displaystyle ' + p)}</div>` : ''}<div class="small">Corrected</div><div class="m x">${K('\\displaystyle ' + w)}</div></div>`).join('')}</details>`;
}
function drawCat(r) {
  const c = r.cat, bad = c.E.filter((e) => !e.zero && !(c.same && e.n === '\\varphi \\varphi')), none = c.E.filter((e) => e.zero), F = c.F.filter((e) => !e.zero), m = (t) => `<div class="m x">${K('\\displaystyle ' + t)}</div>`, n = bad.length + F.length; let h = '';
  $('st').textContent = `${n} equation${n === 1 ? '' : 's'}, ${r.ms} ms`;
  if (!r.hasMeasure) h += `<div class="note warn"><b>There is no √−g.</b> Without it the action is not a scalar density. <button id="ms" style="margin-top:8px">Multiply the action by √−g</button></div>`;
  const v = { yes: ['good', 'It solves your equations.'], if: ['', 'It solves your equations if ' + (c.cond.length > 1 ? 'all of these hold:' : 'this holds:')], no: ['warn', 'It does not solve your equations.'], open: ['warn', 'It does not solve them for a general free function.'] }[c.status];
  const how = [c.fixed.length ? c.fixed.map((q) => K(q + '=' + q + '_{*}')).join(', ') : '', c.vec ? (c.A ? K(c.A) : 'vectors set to zero') : ''].filter(Boolean);
  h += `<div class="card"><h3>Is ${esc(c.name)} a solution?</h3><div class="note ${v[0]}" style="margin-top:10px"><b>${v[1]}</b>${c.cond.map((x) => `<div class="x lg">${K('\\displaystyle ' + x + '=0')}</div>`).join('')}${c.status === 'open' ? ' A special choice of the function could still work.' : ''}</div>${how.length ? `<p class="small" style="margin-top:8px">Tested with ${how.join(' and ')}. Other field profiles may give other answers: use the equations below.</p>` : ''}</div>`;
  h += `<div class="card"><div class="row" style="justify-content:space-between"><h3>Equations on this spacetime</h3><span class="${c.id ? 'good ' : ''}tag">${c.id ? 'Passed the identity test' : 'Reduced symmetry'}</span></div><p class="small" style="margin-top:6px">${K(R`\mathcal E_{\mu\nu}=\frac{2}{\sqrt{-g}}\frac{\delta S}{\delta g^{\mu\nu}}`)}, and each must vanish.</p>`;
  h += bad.map((e) => `<div class="eq">${m(R`\mathcal E_{` + e.n + '}=' + e.tex)}</div>`).join('');
  if (c.same) h += `<p class="small">${K(R`\mathcal E_{\varphi\varphi}=\sin^2\vartheta\,\mathcal E_{\vartheta\vartheta}`)}</p>`;
  if (none.length) h += `<p class="small" style="padding:6px 0">${none.length === 10 ? 'Every component of the metric equation vanishes.' : 'These vanish: ' + none.map((e) => K(R`\mathcal E_{` + e.n + '}')).join(', ') + '.'}</p>`;
  h += c.F.map((e) => `<div class="eq"><div class="top"><span>Vary ${K(e.q)}</span></div>${m((e.zero ? '0' : e.tex) + '=0')}</div>`).join('');
  h += `<details><summary>How these were checked</summary><p class="small">${c.id ? 'Coordinate symmetry links the metric equations to the field equations through a differential identity. The app tested all four components of that identity, and they hold.' : 'The identity that coordinate symmetry would give does not hold here. That is expected when g appears in another way than √−g.'}</p></details></div>`;
  if (!c.id) h += `<div class="note"><h3>Extra conditions, because the symmetry is reduced</h3>${c.idt.map(([x, t]) => `<div class="x lg">${K('\\displaystyle ' + t + '=0')}</div>`).join('')}<p class="small">The equations above imply these. ${c.cart ? '' : 'This action depends on the choice of coordinates. The app uses it in the coordinates shown here, which is not the same theory as the action in Cartesian-type coordinates.'}</p></div>`;
  const list = (t, l, z) => `<details><summary>${t}</summary>${l.length ? l.map(([a, b]) => `<div class="m x">${K('\\displaystyle ' + a + '=' + b)}</div>`).join('') : `<p class="small">${z}</p>`}</details>`;
  h += `<div class="card"><h3>Curvature</h3>${m('R=' + c.R)}${m(R`R_{\mu\nu}R^{\mu\nu}=` + c.R2)}${m(R`R_{\mu\nu\rho\sigma}R^{\mu\nu\rho\sigma}=` + c.K)}${list('Christoffel symbols', c.chr, 'All are zero.')}${list('Riemann tensor, indices down', c.rie, 'All components are zero, so the spacetime is flat.')}${list('Ricci tensor', c.ric, 'All components are zero.')}<p class="small">Only nonzero components are listed, one of each set related by symmetry.</p>${cmpNote(c)}</div>`;
  h += `<div class="row"><button id="cl">Copy LaTeX</button><span class="small" id="cn" role="status"></span></div>`; return h;
}
const catReport = (r) => { const c = r.cat, eq = (l) => ['\\begin{align}', l.map(([a, b]) => '  ' + a + ' &= ' + b).join(' \\\\\n'), '\\end{align}']; return ['% Action workbench', '% Spacetime: ' + c.name + ' (Mueller and Grave 2010, section ' + c.sec + '), signature ' + (S.s > 0 ? '(-+++)' : '(+---)') + ', Ricci sign ' + (S.c > 0 ? '+' : '-'), '\\begin{equation}', '  S=\\int\\mathrm d^4x\\,\\left[' + S.tex + '\\right],\\qquad ' + c.tex, '\\end{equation}', 'Equations, with $\\mathcal E_{\\mu\\nu}=\\frac{2}{\\sqrt{-g}}\\frac{\\delta S}{\\delta g^{\\mu\\nu}}$:', ...eq([...c.E.filter((e) => !e.zero).map((e) => ['\\mathcal E_{' + e.n + '}', e.tex]), ...c.F.filter((e) => !e.zero).map((e) => ['0', e.tex + '\\qquad(\\delta ' + e.q + ')']), ...(c.E.every((e) => e.zero) ? [['\\mathcal E_{\\mu\\nu}', '0']] : [])]), 'Curvature:', ...eq([['R', c.R], ['R_{\\mu\\nu}R^{\\mu\\nu}', c.R2], ['R_{\\mu\\nu\\rho\\sigma}R^{\\mu\\nu\\rho\\sigma}', c.K], ...c.chr, ...c.rie, ...c.ric])].join('\n'); };
function drawResult(r) {
  const box = $('res');
  if (!r.ok) { $('st').textContent = ''; box.innerHTML = `<div class="card"><div class="note warn"><b>${TITLE[r.kind] || 'Problem'}.</b> ${esc(r.msg).replace(/\\Box/g, '□')} ${HINT[r.kind] || ''}</div></div>`; return; }
  if (r.cat) { box.innerHTML = drawCat(r); wire(r); return; }
  const n = r.eqs.filter((e) => !e.zero).length, allok = r.eqs.every((e) => e.ok), imp = r.eqs.filter((e) => e.impossible), zero = r.eqs.filter((e) => e.zero);
  $('st').textContent = `${n} equation${n === 1 ? '' : 's'}, ${r.ms} ms`;
  let h = '';
  if (!r.hasMeasure) h += `<div class="note warn"><b>There is no √−g.</b> Without it the action is not a scalar density. <button id="ms" style="margin-top:8px">Multiply the action by √−g</button></div>`;
  if (imp.length) h += `<div class="note warn"><b>This theory is inconsistent.</b> Varying ${imp.map((e) => K(qt(e.q))).join(', ')} gives an equation with no solution. ${imp.some((e) => e.tex !== '1') ? 'It could hold only if a constant vanished.' : ''}</div>`;
  h += `<div class="card"><div class="row" style="justify-content:space-between"><span class="${allok ? 'good' : 'warn'} tag">${allok ? 'All equations passed the numerical test' : 'Discrepancy found: see below'}</span><div class="row">${r.inv ? `<button id="ou" aria-pressed="${r.unit}">${r.sph ? 'ϱ = r' : 'N = 1'} after varying</button>` : ''}${r.sph ? '' : `<button id="oh" aria-pressed="${r.hub}">Write with H</button>`}</div></div>`;
  h += r.eqs.filter((e) => !e.zero).map((e) => `<div class="eq"><div class="top"><span>Vary ${K(qt(e.q))}${e.combined ? ' <span class="small">(combined with the other shear equation)</span>' : ''}</span><span class="row">${e.constraint ? '<span class="tag">Constraint</span>' : ''}<span class="tag ${e.ok ? 'good' : 'warn'}">${e.ok ? 'Checked' : 'Discrepancy'}</span></span></div><div class="m x">${K('\\displaystyle ' + e.tex + '=0')}</div><details><summary>Show the reasons</summary><p class="small">${reason(e, r)}</p>${e.steps.map((s) => `<div class="m x">${K('\\displaystyle ' + s.sign + (s.op ? s.op + '\\left[' + s.lhs + '\\right]' : s.lhs) + '\\ ,\\qquad ' + s.lhs + '=' + s.rhs)}</div>`).join('')}<p class="small">Their sum is the equation above${e.combined ? ', after combining' : ''}. ${e.ok ? 'Test: a small change of this variable in the action integral agreed with the equation to ' + e.err.toExponential(0) + '.' : 'Test: the action integral disagreed by ' + e.err.toExponential(1) + '. Do not trust this equation.'}</p></details></div>`).join('');
  if (zero.length) h += `<p class="small" style="padding-top:10px">Varying ${zero.map((e) => K(qt(e.q))).join(', ')} gives 0 = 0.</p>`;
  h += '</div>';
  if (!r.inv && r.hasMeasure) h += `<div class="note"><h3>Extra condition, because the symmetry is reduced</h3><div class="x" style="font-size:17px;padding:8px 0">${K(R`\frac{\mathrm d}{\mathrm dt}\left[` + r.K + R`\right]=0`, true)}</div><p class="small">The action changes when the time coordinate is relabelled, so N cannot be set to 1. The equations above imply this condition, and it fixes N(t).</p></div>`;
  if (r.known) h += knownCard(r.known);
  if (r.vectors) h += `<div class="note warn">The vector is taken as ${S.bg === 'sph' ? K('A_\\mu=(A_0,A_r,0,0)') + ', so there is no magnetic charge' : S.bg === 'flrw' ? K('A_\\mu=(A_0,0,0,0)') + ', the only choice that keeps FLRW isotropic' : K('A_\\mu=(A_0,A_1,0,0)') + ', so it points along x'}. Off-diagonal metric equations cannot be seen from this reduced action.</div>`;
  const leg = []; if (r.hub) leg.push(K('H=\\dot a/a')); if (r.shear) leg.push(K(R`\sigma_{\rm sh}^2=\tfrac12(\dot\beta_1^2+\dot\beta_2^2+\dot\beta_3^2)`)); if (r.usesG) leg.push(r.sph ? K('\\sqrt{-g}=\\sqrt{u/w}\\,\\varrho^2\\sin\\theta') + ' <span class="small">(the factor sin θ is dropped from L)</span>' : K('g\\equiv|\\det g_{\\mu\\nu}|=N^2a^6')); if (r.usesR) leg.push(K('R=' + r.R));
  if (leg.length) h += `<div class="card"><h3>Notation</h3>${leg.map((l) => `<div class="x">${l}</div>`).join('')}</div>`;
  h += `<div class="card"><h3>Reduced Lagrangian</h3><div class="x lg">${K('\\displaystyle L=' + r.L)}</div><div class="row"><button id="cl">Copy LaTeX</button><button id="cs">Copy SymPy check</button><span class="small" id="cn" role="status"></span></div><p class="small" style="margin-top:8px">The SymPy script repeats the variation on your own machine and compares every equation.</p></div>`;
  box.innerHTML = h; wire(r);
}
function wire(r) {
  const on = (i, f) => { const e = $(i); if (e) e.onclick = f; };
  on('ou', () => { S.unit = !S.unit; keep(); run(); }); on('oh', () => { S.hub = !S.hub; keep(); run(); }); on('ms', () => setTex(R`\sqrt{-g}\,\left(` + S.tex + R`\right)`));
  const copy = async (t, w) => { try { await navigator.clipboard.writeText(t); $('cn').textContent = w + ' copied.'; } catch (e) { const a = document.createElement('textarea'); a.value = t; a.rows = 8; a.style.width = '100%'; a.setAttribute('aria-label', w); $('cn').textContent = 'Copying was blocked. Select the text below.'; $('cn').parentElement.after(a); a.select(); } };
  const kn = $('kn'); if (kn) kn.onchange = () => { S.known = kn.value; keep(); run(); };
  on('cl', () => copy(r.cat ? catReport(r) : report(r), 'LaTeX')); on('cs', () => copy(r.py, 'SymPy script'));
}
const reason = (e, r) => e.q === 'u' ? 'The function u multiplies dt², so its equation is the tt equation. For a perfect fluid it would contain the energy density.' : e.q === 'w' ? 'The function w plays the part of a lapse along r: relabelling r changes it freely. Its equation is therefore a constraint and has the fewest derivatives.' : e.q === '\\varrho' ? 'This is the angular equation. It follows from the others when the action has full coordinate symmetry, so it is a useful check.' : e.q === 'N' ? (r.inv ? 'The lapse measures how fast the clock t runs, which has no physical meaning. Its equation is therefore a constraint: the generalised Friedmann equation.' : 'This is the generalised Friedmann equation. Here it does not follow from a symmetry, so N is a real variable.') : e.q === 'a' ? 'The scale factor gives the acceleration equation. Terms with second derivatives of a in L need two integrations by parts.' : /beta/.test(e.q) ? 'The two shear equations are mixed, because β₃ depends on both. The combination shown separates them and is equivalent to the pair.' : /_0$/.test(e.q) ? 'The time component of the vector has no velocity in most theories, so its equation is a constraint.' : 'Each derivative that acts on the variation is moved away by an integration by parts, which gives the alternating signs.';
function report(r) { const D = (q) => q; return ['% Action workbench', '% Background: ' + ({ flrw: 'flat FLRW', bianchi: 'Bianchi I', sph: 'static spherical' }[S.bg]) + ', signature ' + (S.s > 0 ? '(-+++)' : '(+---)') + ', Ricci sign ' + (S.c > 0 ? '+' : '-'), '\\begin{equation}', '  S=\\int\\mathrm d^4x\\,\\left[' + S.tex + '\\right]', '\\end{equation}', 'Reduced Lagrangian:', '\\begin{equation}', '  L=' + r.L, '\\end{equation}', 'Equations of motion' + (r.unit ? (r.sph ? ' ($\\varrho=r$ after the variation)' : ' ($N=1$ after the variation)') : '') + ':', '\\begin{align}', r.eqs.filter((e) => !e.zero).map((e) => '  \\delta ' + D(e.q) + ':\\quad & ' + e.tex + '=0').join(' \\\\\n'), '\\end{align}', ...(r.K && r.hasMeasure ? ['Extra condition:', '\\begin{equation}', '  \\frac{\\mathrm d}{\\mathrm dt}\\left[' + r.K + '\\right]=0', '\\end{equation}'] : [])].join('\n'); }

/* ---------- start ---------- */
function start(d) {
  try { load(JSON.parse(localStorage.getItem(KEY))); } catch (e) { /* nothing saved */ } load(d);
  $('src').value = S.tex; $('pal').querySelectorAll('button').forEach((b, i) => { b.innerHTML = K(PAL[i][0]); });
  drawControls(); drawDefs(); preview(); run(); hot?.snapshot?.(() => S);
}
if (hot?.ready) hot.ready(start); else start(hot?.data);
}

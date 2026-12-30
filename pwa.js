/* Install button, offline copy and updates. */
(() => {
  const bar = document.getElementById('pw'), say = (t, b, f) => { bar.hidden = false; bar.textContent = ''; const s = document.createElement('span'); s.textContent = t; s.style.color = 'inherit'; bar.append(s); if (b) { const x = document.createElement('button'); x.textContent = b; x.onclick = f; bar.append(x); } };
  const inst = document.getElementById('in'); let ask = null;
  addEventListener('beforeinstallprompt', (e) => { e.preventDefault(); ask = e; inst.hidden = false; });
  inst.onclick = async () => { if (!ask) return; const a = ask; ask = null; inst.hidden = true; await a.prompt(); };
  addEventListener('appinstalled', () => { inst.hidden = true; navigator.storage?.persist?.(); });
  if (!('serviceWorker' in navigator)) return;
  const had = !!navigator.serviceWorker.controller; let going = false;
  navigator.serviceWorker.addEventListener('controllerchange', () => { if (had && !going) { going = true; location.reload(); } });
  navigator.serviceWorker.register('sw.js').then((g) => {
    const ready = (w) => say('A new version is ready.', 'Update', () => w.postMessage('update'));
    if (g.waiting && had) ready(g.waiting);
    g.addEventListener('updatefound', () => { const w = g.installing; w.addEventListener('statechange', () => { if (w.state === 'installed') { if (navigator.serviceWorker.controller) ready(w); else { say('Saved on this device. The app now works without internet.'); setTimeout(() => { bar.hidden = true; }, 6000); } } }); });
  }).catch(() => say('The offline copy could not be saved, so the app needs internet for now.'));
})();

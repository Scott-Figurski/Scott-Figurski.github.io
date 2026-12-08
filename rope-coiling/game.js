/* Liquid rope coiling: rendering, input and pattern generation. Physics lives in physics.js. */
(function () {
  'use strict';
  var P = window.RopePhysics;
  function $(id) { return document.getElementById(id); }
  var cv = $('main'), ctx = cv.getContext('2d');
  var tc = $('top'), tctx = tc.getContext('2d');
  var bar = $('regimeBar'), bctx = bar.getContext('2d');

  var HMIN = 0.003, HMAX = 0.5, QMIN = 5e-9, QMAX = 5e-6; // m, m^3/s (0.005-5 mL/s)
  var DMIN = 0.001, DMAX = 0.015; // m, nozzle exit diameter (1-15 mm), default 4 mm
  var REG_COLORS = { V: '#5b8def', G: '#2fa36b', IG: '#e08a1e', I: '#d0453a', none: '#b9b4aa' };
  var REG_NAMES = { V: 'Viscous', G: 'Gravitational', IG: 'Inertio-gravitational', I: 'Inertial', none: 'No coiling' };
  var TILT = 0.3;          // apparent view-from-above tilt of the side view
  var LAYERS = 5;          // rope layers kept in the visible stack
  var DPHI = 0.1;          // rad of pattern phase between deposited rope points

  var S = { fluid: 'honey', H: 0.03, Q: 1e-7, D: 0.004, end: 'puddle', paused: false };
  var phys = null, needPhys = true, needMap = true, lastMapT = -1e9;
  var W = 0, Hh = 0, DPR = 1, TS = 0;
  var spin = Math.random() < 0.5 ? 1 : -1;  // spontaneous symmetry breaking: either direction
  var time = 0, lastT = null;

  // smoothed display state
  var sm = { a: 0, R: 0, U1: 0, Mc: 0, Rext: 0, rp: 0, hTop: 0, slow: 1 };
  var trail = [];      // deposited rope points {x,y,z,a}
  var tracers = [];
  for (var i = 0; i < 9; i++) tracers.push(i / 9);

  // ---------- pattern generator (drives both views) ----------
  // A pattern is a parametric contact-point path; phase advances at its own (real) angular
  // frequency divided by the global slow-motion factor.
  function patTargets(key) {
    if (key === 'G') return [phys.RG, phys.OmegaG];
    if (key === 'I') return [phys.RI, phys.OmegaI];
    return [phys.R, phys.Omega];
  }
  function makePat(type, key, label) {
    var t = patTargets(key);
    return { type: type, key: key, label: label, R: t[0], Om: t[1], phase: Math.random() * 6.283, psi: 0, age: 0, dur: 0 };
  }
  function patPos(p) {
    var c = Math.cos(p.phase), s = Math.sin(p.phase);
    if (p.type === 'fig8') {           // figure-of-eight (lemniscate of Gerono)
      var ang = p.psi;                 // slow drift of the 8's orientation
      var x = 1.25 * p.R * s, y = 1.25 * p.R * s * c * spin;
      return [x * Math.cos(ang) - y * Math.sin(ang), x * Math.sin(ang) + y * Math.cos(ang)];
    }
    if (p.type === 'translated') {     // coil whose centre wanders around: translated coiling
      var e = 0.75 * p.R;
      return [e * Math.cos(p.psi) + 0.85 * p.R * c, e * Math.sin(p.psi) + 0.85 * p.R * s * spin];
    }
    return [p.R * c, p.R * s * spin];
  }
  var gen = { cur: null, prev: null, blend: 1, igMode: false };
  function chooseIG() {
    var w = phys.igPos;
    var opts = [
      ['coil', 'G', 'slow coil (gravitational branch)', 1.2 - w],
      ['coil', 'I', 'fast coil (inertial branch)', 0.2 + w],
      ['fig8', 'M', 'figure-of-eight', 0.9],
      ['translated', 'M', 'translated (wandering) coil', 0.55]
    ];
    var cur = gen.cur, tot = 0, k;
    var avail = opts.filter(function (o) { return !(cur && cur.type === o[0] && cur.key === o[1]); });
    for (k = 0; k < avail.length; k++) tot += avail[k][3];
    var r = Math.random() * tot;
    for (k = 0; k < avail.length; k++) { r -= avail[k][3]; if (r <= 0) break; }
    var o = avail[Math.min(k, avail.length - 1)];
    var p = makePat(o[0], o[1], o[2]);
    p.dur = 2.8 + Math.random() * 3;
    return p;
  }
  function switchTo(p) {
    if (gen.cur) { gen.prev = gen.cur; gen.blend = 0; }
    gen.cur = p;
  }
  function updateGen(dt) {
    var ig = phys.regime === 'IG';
    if (ig && !gen.igMode) { gen.igMode = true; switchTo(chooseIG()); }
    if (!ig && gen.igMode) { gen.igMode = false; switchTo(makePat('coil', 'main', '')); }
    if (!gen.cur) gen.cur = makePat('coil', 'main', '');
    if (ig) { gen.cur.age += dt; if (gen.cur.age > gen.cur.dur) switchTo(chooseIG()); }
    var k = 1 - Math.exp(-dt / 0.35);
    [gen.cur, gen.prev].forEach(function (p) {
      if (!p) return;
      var t = patTargets(p.key);
      p.R += (t[0] - p.R) * k; p.Om += (t[1] - p.Om) * k;
    });
    if (gen.prev) { gen.blend += dt / 0.8; if (gen.blend >= 1) { gen.blend = 1; gen.prev = null; } }
  }
  function advancePhase(p, dphi) {
    p.phase += dphi * (p.type === 'fig8' ? 0.8 : 1);
    p.psi += dphi * (p.type === 'fig8' ? 0.015 : 0.06);
  }
  function blendW() { var b = gen.blend; return b * b * (3 - 2 * b); }
  function contactPos() {
    var c = patPos(gen.cur);
    if (!gen.prev) return c;
    var p = patPos(gen.prev), b = blendW();
    return [p[0] + (c[0] - p[0]) * b, p[1] + (c[1] - p[1]) * b];
  }
  function curOmega() {
    if (!gen.prev) return gen.cur.Om;
    var b = blendW();
    return gen.prev.Om + (gen.cur.Om - gen.prev.Om) * b;
  }
  function patExtent() {
    if (phys.regime === 'IG') return Math.max(phys.RG, phys.RI, 1.6 * phys.R);
    return phys.R;
  }

  // ---------- physics refresh ----------
  function refresh() {
    phys = P.compute(S.fluid, S.H, S.Q, S.D / 2);
    needPhys = false;
    if (!sm.a) { sm.a = phys.a; sm.R = phys.R; sm.U1 = phys.U1; }
    updatePanel();
  }

  // ---------- UI ----------
  var hS = $('hSlider'), qS = $('qSlider'), dS = $('dSlider');
  function hFromS(v) { return HMIN * Math.pow(HMAX / HMIN, v / 1000); }
  function sFromH(h) { return 1000 * Math.log(h / HMIN) / Math.log(HMAX / HMIN); }
  function qFromS(v) { return QMIN * Math.pow(QMAX / QMIN, v / 1000); }
  function sFromQ(q) { return 1000 * Math.log(q / QMIN) / Math.log(QMAX / QMIN); }
  function fmtLen(m) {
    if (m < 1e-3) return (m * 1e3).toFixed(2) + ' mm';
    if (m < 0.01) return (m * 1e3).toFixed(1) + ' mm';
    return (m * 100).toFixed(m < 0.1 ? 1 : 0) + ' cm';
  }
  function fmtQ(q) { var ml = q * 1e6; return (ml < 0.1 ? ml.toFixed(3) : ml < 1 ? ml.toFixed(2) : ml.toFixed(1)) + ' mL/s'; }
  function sig(x, n) { if (!isFinite(x)) return '–'; if (x === 0) return '0'; var d = Math.max(0, n - 1 - Math.floor(Math.log10(Math.abs(x)))); return x.toFixed(Math.min(d, 4)); }

  function dFromS(v) { return DMIN * Math.pow(DMAX / DMIN, v / 1000); }
  function sFromD(d) { return 1000 * Math.log(d / DMIN) / Math.log(DMAX / DMIN); }
  hS.value = sFromH(S.H); qS.value = sFromQ(S.Q); dS.value = sFromD(S.D);
  hS.addEventListener('input', function () { S.H = hFromS(+hS.value); needPhys = true; });
  qS.addEventListener('input', function () { S.Q = qFromS(+qS.value); needPhys = true; needMap = true; });
  dS.addEventListener('input', function () { S.D = dFromS(+dS.value); needPhys = true; needMap = true; });
  var fluidBtns = document.querySelectorAll('[data-fluid]');
  function setFluid(f) {
    S.fluid = f; needPhys = true; needMap = true;
    fluidBtns.forEach(function (b) { b.setAttribute('aria-checked', b.dataset.fluid === f ? 'true' : 'false'); });
    $('fluidNote').textContent = P.FLUIDS[f].note;
    clearCoil();
  }
  fluidBtns.forEach(function (b) { b.addEventListener('click', function () { setFluid(b.dataset.fluid); }); });
  var endBtns = document.querySelectorAll('[data-end]');
  function setEnd(e) { S.end = e; endBtns.forEach(function (b) { b.setAttribute('aria-checked', b.dataset.end === e ? 'true' : 'false'); }); }
  endBtns.forEach(function (b) { b.addEventListener('click', function () { setEnd(b.dataset.end); }); });
  $('pauseBtn').addEventListener('click', function () { S.paused = !S.paused; this.textContent = S.paused ? 'Play' : 'Pause'; });
  function clearCoil() { trail = []; sm.hTop = 0; sm.rp = 0; spin = Math.random() < 0.5 ? 1 : -1; }
  $('resetBtn').addEventListener('click', clearCoil);
  var panel = $('panel');
  $('panelTab').addEventListener('click', function () {
    panel.classList.toggle('collapsed'); rects.t = -1e9; needMap = true;
    this.setAttribute('aria-expanded', panel.classList.contains('collapsed') ? 'false' : 'true');
  });
  var about = $('about');
  $('infoBtn').addEventListener('click', function () { about.classList.remove('hidden'); });
  $('aboutClose').addEventListener('click', function () { about.classList.add('hidden'); });
  about.addEventListener('click', function (e) { if (e.target === about) about.classList.add('hidden'); });
  document.addEventListener('keydown', function (e) { if (e.key === 'Escape') about.classList.add('hidden'); });

  var regItems = document.querySelectorAll('#regimeList li');
  function updatePanel() {
    $('hVal').textContent = fmtLen(S.H);
    $('qVal').textContent = fmtQ(S.Q);
    $('dVal').textContent = (S.D * 1e3).toFixed(1) + ' mm';
    regItems.forEach(function (li) { li.classList.toggle('on', li.dataset.r === phys.regime); });
    $('noCoil').classList.toggle('hidden', phys.regime !== 'none');
    var rows = [
      ['Height H', fmtLen(S.H)],
      ['Flow rate Q', fmtQ(S.Q)],
      ['Exit speed U₀', sig(phys.U0, 2) + ' m/s'],
      ['Stream radius at coil a', fmtLen(phys.a)],
      ['Rope speed U₁', sig(phys.U1, 2) + ' m/s'],
      ['Coil radius R', phys.regime === 'none' ? '–' : fmtLen(phys.R)],
      ['Coiling Ω', phys.regime === 'none' ? '–' : sig(phys.Omega, 3) + ' rad/s'],
      ['Frequency f', phys.regime === 'none' ? '–' : sig(phys.Omega / (2 * Math.PI), 3) + ' Hz'],
      ['H (g/ν²)^⅓', sig(phys.Hs, 2)],
      [S.fluid === 'ketchup' ? 'µ (effective)' : 'Viscosity µ', sig(phys.mu, 2) + ' Pa·s']
    ];
    var opt = { 1: 1, 2: 1, 4: 1, 6: 1, 8: 1, 9: 1 }; // rows hidden on small screens
    $('stats').innerHTML = rows.map(function (r, i) { return '<tr' + (opt[i] ? ' class="opt"' : '') + '><td>' + r[0] + '</td><td>' + r[1] + '</td></tr>'; }).join('');
  }
  /* Regime-by-height bar: colours drawn from precise band boundaries; each letter label is centred
   * on its own band. Labels are hidden when their band is missing or too narrow to hold them;
   * the colour key below always shows what each colour means. */
  var mapLabels = $('mapLabels'), mapBands = [], mapLabelKey = '';
  function drawRegimeBar() {
    var w = bar.clientWidth || 200, h = bar.clientHeight || 14;
    if (bar.width !== Math.round(w * DPR) || bar.height !== Math.round(h * DPR)) { bar.width = Math.round(w * DPR); bar.height = Math.round(h * DPR); }
    bctx.setTransform(DPR, 0, 0, DPR, 0, 0);
    bctx.clearRect(0, 0, w, h);
    var bands = P.regimeBands(S.fluid, S.Q, HMIN, HMAX, S.D / 2);
    mapBands = bands;
    for (var i = 0; i < bands.length; i++) {
      var b = bands[i];
      bctx.fillStyle = REG_COLORS[b.regime];
      bctx.fillRect(b.f0 * w, 0, (b.f1 - b.f0) * w + 0.5, h);
      if (i > 0) { bctx.fillStyle = 'rgba(255,255,255,.7)'; bctx.fillRect(b.f0 * w - 0.5, 0, 1, h); }
    }
    placeMapLabels(w);
  }
  function placeMapLabels(w) {
    var placed = [], key = [];
    for (var i = 0; i < mapBands.length; i++) {
      var b = mapBands[i];
      if (b.regime === 'none') continue;
      var bw = (b.f1 - b.f0) * w, need = b.regime.length * 7 + 4;
      if (bw < need) continue; // too narrow to fit its letters: hidden (colour key still explains it)
      var half = (b.regime.length * 6.5 + 2) / 2;
      var x = Math.max(half, Math.min(w - half, 0.5 * (b.f0 + b.f1) * w)); // keep edge labels fully visible
      placed.push({ regime: b.regime, x: x, f0: b.f0, f1: b.f1 });
    }
    var html = placed.map(function (p) {
      key.push(p.regime + '@' + p.x.toFixed(1));
      return '<span class="' + p.regime + '" style="left:' + p.x.toFixed(1) + 'px;color:' + REG_COLORS[p.regime] + '">' + p.regime + '</span>';
    }).join('');
    var k = key.join('|');
    if (k !== mapLabelKey) { mapLabels.innerHTML = html; mapLabelKey = k; }
    mapLabels._placed = placed;
  }
  var mapMarker = $('mapMarker');
  function drawMapMarker() {
    var x = 100 * Math.log(S.H / HMIN) / Math.log(HMAX / HMIN);
    var v = x.toFixed(2) + '%';
    if (mapMarker.style.left !== v) mapMarker.style.left = v;
  }

  // ---------- layout ----------
  function resize() {
    DPR = Math.min(2, window.devicePixelRatio || 1);
    W = window.innerWidth; Hh = window.innerHeight;
    cv.width = Math.round(W * DPR); cv.height = Math.round(Hh * DPR);
    var ts = tc.clientWidth || 200; TS = ts;
    tc.width = Math.round(ts * DPR); tc.height = Math.round(ts * DPR);
    needMap = true;
  }
  window.addEventListener('resize', function () { resize(); rects.t = -1e9; needMap = true; });

  var rects = { t: -1e9 };
  function layout() {
    var mobile = W < 760;
    var cx = W / 2;
    var Yf = Hh * 0.8, top = 80;
    if (mobile) {
      var now = performance.now();
      if (now - rects.t > 500) {
        rects.t = now;
        rects.reg = $('regime').getBoundingClientRect();
        rects.pan = panel.classList.contains('collapsed') ? null : panel.getBoundingClientRect();
        rects.top = $('topview').getBoundingClientRect();
      }
      var lowCard = Math.min(rects.pan ? rects.pan.top : Hh, rects.top.top);
      Yf = Math.max(Hh * 0.45, lowCard - 34);
      top = Math.min(rects.reg.bottom + 20, Yf - 120);
      cx = W * 0.5;
    }
    return { mobile: mobile, cx: cx, Yf: Yf, top: top, avail: Yf - top, Mn: (mobile ? 2.2 : 3.2) * 1000 };
  }
  var H0 = 0.01;
  function fh(h) { return Math.log(1 + h / H0) / Math.log(1 + HMAX / H0); }

  // ---------- simulation step ----------
  function step(dt) {
    updateGen(dt);
    var k = 1 - Math.exp(-dt / 0.3);
    sm.a += (phys.a - sm.a) * k; sm.R += (phys.R - sm.R) * k; sm.U1 += (phys.U1 - sm.U1) * k;
    var coiling = phys.regime !== 'none';
    var Om = coiling ? curOmega() : 0;
    var fReal = Om / (2 * Math.PI);
    var fAnim = fReal <= 2 ? fReal : 2 * Math.pow(fReal / 2, 0.3);
    var slowT = fReal > 0 ? Math.max(1, fReal / fAnim) : 1;
    sm.slow += (slowT - sm.slow) * k;
    var dphi = (Om / sm.slow) * dt;
    // tracers in the falling stream
    for (var i = 0; i < tracers.length; i++) {
      var z = tracers[i] * S.H;
      var U = uAt(z);
      tracers[i] += U * dt / sm.slow / S.H;
      if (tracers[i] > 1) tracers[i] -= 1;
    }
    var revRate = dphi / (2 * Math.PI) / Math.max(dt, 1e-6);
    var layer = 2 * sm.a;
    var targetTop = LAYERS * layer;
    var vs;
    if (coiling) {
      // build the stack up, then let it sink at one rope layer per revolution
      if (sm.hTop < targetTop) sm.hTop = Math.min(targetTop, sm.hTop + layer * revRate * dt * 1.0);
      else sm.hTop += (targetTop - sm.hTop) * k;
      vs = sm.hTop >= targetTop * 0.98 ? layer * revRate : 0.15 * layer * revRate;
      // deposit points
      gen.acc = (gen.acc || 0) + dphi;
      var guard = 0;
      while (gen.acc >= DPHI && guard++ < 400) {
        gen.acc -= DPHI;
        advancePhase(gen.cur, DPHI); if (gen.prev) advancePhase(gen.prev, DPHI * gen.prev.Om / Math.max(gen.cur.Om, 1e-9));
        var p = contactPos();
        trail.push({ x: p[0], y: p[1], z: sm.hTop, a: sm.a });
      }
    } else {
      // no coiling: the thread just builds a mound that spreads
      sm.hTop += (Math.min(S.H * 0.3, 3 * layer) - sm.hTop) * k * 0.3;
      vs = layer * 0.5;
      if (Math.random() < 0.5) trail.push({ x: (Math.random() - 0.5) * sm.a, y: (Math.random() - 0.5) * sm.a, z: sm.hTop * 0.6, a: sm.a * 1.4 });
    }
    var L = layout();
    var killZ = S.end === 'sink' ? -(Hh - L.Yf + 40) / Math.max(sm.Mz || 1, 1) : -layer * 0.8;
    for (var j = 0; j < trail.length; j++) trail[j].z -= vs * dt;
    var cut = 0;
    while (cut < trail.length && trail[cut].z < killZ) cut++;
    if (cut) trail.splice(0, cut);
    // Keep only the most recent rope: a few layers in the puddle stack, a longer column when sinking.
    // (Also stops stale, oversized rope from a previous setting lingering when the new rope is thin
    // and therefore sinks very slowly.)
    var perRev = Math.round(2 * Math.PI / DPHI);
    var maxPts = S.end === 'puddle' ? (LAYERS + 2) * perRev : 6000;
    if (trail.length > maxPts) trail.splice(0, trail.length - maxPts);
    // puddle grows slowly towards a few coil diameters
    var rpMax = Math.max(2.2 * sm.Rext, 5 * sm.a);
    if (S.end === 'puddle') sm.rp += (rpMax - sm.rp) * (1 - Math.exp(-dt / 6)); else sm.rp *= Math.exp(-dt / 2);
  }
  function uAt(z) {
    var pr = phys.prof, n = pr.length - 1;
    var f = Math.max(0, Math.min(1, z / S.H)) * n, i0 = Math.floor(f), i1 = Math.min(n, i0 + 1), t = f - i0;
    return pr[i0][1] + (pr[i1][1] - pr[i0][1]) * t;
  }
  function rAt(z) { return Math.sqrt(S.Q / (Math.PI * uAt(z))); }

  // ---------- drawing ----------
  function rgba(c, a) { return 'rgba(' + c[0] + ',' + c[1] + ',' + c[2] + ',' + a.toFixed(3) + ')'; }
  function shade(c, f) { return [Math.round(c[0] * f), Math.round(c[1] * f), Math.round(c[2] * f)]; }
  function niceBar(pxPerM, maxPx) {
    var cands = [1e-4, 2e-4, 5e-4, 1e-3, 2e-3, 5e-3, 1e-2, 2e-2, 5e-2];
    var best = cands[0];
    for (var i = 0; i < cands.length; i++) if (cands[i] * pxPerM <= maxPx) best = cands[i];
    return best;
  }
  function barLabel(m) { return m < 1e-3 ? (m * 1e3).toFixed(1) + ' mm' : m < 1e-2 ? (m * 1e3).toFixed(0) + ' mm' : (m * 100).toFixed(0) + ' cm'; }

  function drawMain() {
    var L = layout(), f = phys.fluid, col = f.color;
    ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
    var g = ctx.createLinearGradient(0, 0, 0, Hh);
    g.addColorStop(0, '#f7f5f0'); g.addColorStop(1, '#ebe6db');
    ctx.fillStyle = g; ctx.fillRect(0, 0, W, Hh);

    // magnification for the coil zone
    var targetRext = patExtent() + phys.a;
    sm.Rext = sm.Rext ? sm.Rext + (targetRext - sm.Rext) * 0.06 : targetRext;
    var tipY = L.Yf - fh(S.H) * L.avail;
    // one isotropic magnification for the coil zone: fit the coil width, and keep the stack
    // of rope layers well below the nozzle
    var stackPxMax = Math.min(L.mobile ? 0.3 * L.avail : 0.25 * L.avail, 0.75 * (L.Yf - tipY));
    var McT = Math.min(Math.min(L.mobile ? 0.17 * W : 0.14 * W, 220) / sm.Rext,
                       stackPxMax / Math.max((LAYERS + 1) * 2 * phys.a, 1e-9));
    sm.Mc = sm.Mc ? sm.Mc + (McT - sm.Mc) * 0.06 : McT;
    var Mc = sm.Mc, Mz = Mc;
    sm.Mz = Mz;
    var cx = L.cx, Yf = L.Yf;
    function proj(x, y, z) { return [cx + x * Mc, Yf - z * Mz - y * Mc * TILT]; }

    // table / floor
    if (S.end === 'puddle') {
      ctx.fillStyle = '#ddd5c5'; ctx.fillRect(0, Yf, W, Hh - Yf);
      ctx.fillStyle = 'rgba(255,255,255,.9)';
      var plateR = Math.min(0.46 * W, Math.max(sm.rp * Mc * 1.25, 60));
      ctx.beginPath(); ctx.ellipse(cx, Yf, plateR, Math.max(6, plateR * TILT), 0, 0, Math.PI * 2); ctx.fill();
      ctx.strokeStyle = '#cfc6b5'; ctx.lineWidth = 1; ctx.stroke();
      var rpx = Math.min(sm.rp * Mc, 0.44 * W);
      if (rpx > 1) {
        ctx.fillStyle = rgba(col, Math.min(1, f.alpha + 0.12));
        ctx.beginPath(); ctx.ellipse(cx, Yf, rpx, rpx * TILT, 0, 0, Math.PI * 2); ctx.fill();
        ctx.fillStyle = rgba(f.highlight, 0.35);
        ctx.beginPath(); ctx.ellipse(cx - rpx * 0.25, Yf - rpx * TILT * 0.35, rpx * 0.45, rpx * TILT * 0.25, 0, 0, Math.PI * 2); ctx.fill();
      }
    } else {
      var sg = ctx.createLinearGradient(0, Yf, 0, Hh);
      sg.addColorStop(0, 'rgba(0,0,0,0.04)'); sg.addColorStop(1, 'rgba(0,0,0,0.0)');
      ctx.fillStyle = sg; ctx.fillRect(0, Yf, W, Hh - Yf);
      ctx.setLineDash([6, 6]); ctx.strokeStyle = '#bdb4a3'; ctx.beginPath(); ctx.moveTo(0, Yf); ctx.lineTo(W, Yf); ctx.stroke(); ctx.setLineDash([]);
    }

    // ruler (log-like height axis)
    var rx = cx - Math.max(90, Math.min(220, W * 0.17));
    ctx.strokeStyle = '#9d9585'; ctx.fillStyle = '#6f685c'; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(rx, Yf); ctx.lineTo(rx, Yf - L.avail); ctx.stroke();
    ctx.font = '11px system-ui,sans-serif'; ctx.textAlign = 'right'; ctx.textBaseline = 'middle';
    [0.005, 0.01, 0.02, 0.05, 0.1, 0.2, 0.3, 0.5].forEach(function (h) {
      var y = Yf - fh(h) * L.avail;
      ctx.beginPath(); ctx.moveTo(rx - 5, y); ctx.lineTo(rx, y); ctx.stroke();
      ctx.fillText(h < 0.01 ? (h * 1000) + ' mm' : (h * 100) + ' cm', rx - 8, y);
    });
    ctx.setLineDash([3, 4]); ctx.strokeStyle = 'rgba(0,0,0,.25)';
    ctx.beginPath(); ctx.moveTo(rx, tipY); ctx.lineTo(cx - 20, tipY); ctx.stroke(); ctx.setLineDash([]);
    ctx.fillStyle = '#1f2328'; ctx.textAlign = 'left'; ctx.font = '600 12px system-ui,sans-serif';
    ctx.beginPath(); ctx.moveTo(rx, tipY); ctx.lineTo(rx + 7, tipY - 5); ctx.lineTo(rx + 7, tipY + 5); ctx.fill();
    ctx.fillText('H = ' + fmtLen(S.H), rx + 10, tipY - 10);

    // coil stack: back half, then thread, then front half
    var cp = contactPos ? (gen.cur ? contactPos() : [0, 0]) : [0, 0];
    if (phys.regime === 'none') cp = [0, 0];
    drawTrail(proj, Mc, Mz, col, f, 1);
    drawThread(L, tipY, proj(cp[0], cp[1], sm.hTop), Mc, col, f);
    drawTrail(proj, Mc, Mz, col, f, -1);

    drawDispenser(cx, tipY, L, col, f);

    // scale bar & labels near the coil
    var sb = niceBar(Mc, 90);
    var bx = cx + Math.min(0.3 * W, Math.max(80, sm.Rext * Mc + 40)), by = Math.min(Hh - 20, Yf + 34);
    if (L.mobile) { bx = 14; by = (rects.top ? rects.top.top : Hh) - 42; }
    var slowTxt = sm.slow < 10 ? sm.slow.toFixed(1) : Math.round(sm.slow);
    var lab2 = (sm.slow > 1.15 && phys.regime !== 'none') ? (L.mobile ? 'slow-mo ×' + slowTxt + ' (' + sig(curOmega() / 6.2832, 3) + ' Hz)' : 'slow motion ×' + slowTxt + ' (real coiling ' + sig(curOmega() / 6.2832, 3) + ' Hz)') : '';
    ctx.font = '11px system-ui,sans-serif';
    var bwid = Math.max(ctx.measureText(barLabel(sb) + (L.mobile ? ' (magnified)' : ' (coil zone, magnified)')).width, lab2 ? ctx.measureText(lab2).width : 0, sb * Mc) + 14;
    if (bx + bwid > W - 6) bx = W - 6 - bwid;
    ctx.fillStyle = 'rgba(255,255,255,0.82)'; roundRect(bx - 7, by - 21, bwid, lab2 ? 46 : 30, 6); ctx.fill();
    ctx.strokeStyle = '#1f2328'; ctx.lineWidth = 2;
    ctx.beginPath(); ctx.moveTo(bx, by); ctx.lineTo(bx + sb * Mc, by); ctx.moveTo(bx, by - 4); ctx.lineTo(bx, by + 4); ctx.moveTo(bx + sb * Mc, by - 4); ctx.lineTo(bx + sb * Mc, by + 4); ctx.stroke();
    ctx.fillStyle = '#1f2328'; ctx.font = '11px system-ui,sans-serif'; ctx.textAlign = 'left'; ctx.textBaseline = 'alphabetic';
    ctx.fillText(barLabel(sb) + (L.mobile ? ' (magnified)' : ' (coil zone, magnified)'), bx, by - 7);
    if (lab2) { ctx.fillStyle = '#7a3e00'; ctx.fillText(lab2, bx, by + 18); }
    if (!L.mobile) {
      ctx.fillStyle = '#8a8274'; ctx.textAlign = 'center';
      ctx.fillText('Side view · height axis is logarithmic · stream & coil widths magnified', cx, Hh - 10);
    }
  }

  function drawTrail(proj, Mc, Mz, col, f, side) {
    // side = 1: far half (y > 0), side = -1: near half
    var n = trail.length; if (n < 2) return;
    var farCol = shade(col, 0.72), base = col;
    ctx.lineCap = 'round'; ctx.lineJoin = 'round';
    var lastBand = -1;
    for (var i = 1; i < n; i++) {
      var p0 = trail[i - 1], p1 = trail[i];
      var my = (p0.y + p1.y) * 0.5;
      if (side > 0 ? my < 0 : my >= 0) continue;
      var dx = p1.x - p0.x, dy = p1.y - p0.y;
      if (dx * dx + dy * dy > Math.pow(3 * Math.max(sm.R, sm.a), 2)) continue;
      var z = p1.z;
      var alpha = f.alpha;
      if (S.end === 'puddle' && z < 2 * p1.a) alpha *= Math.max(0, (z + 0.8 * p1.a) / (2.8 * p1.a));
      if (alpha <= 0.02) continue;
      var a0 = proj(p0.x, p0.y, p0.z), a1 = proj(p1.x, p1.y, p1.z);
      var w = Math.max(1, 2 * p1.a * Mc);
      var depth = side > 0 ? 0.72 + 0.1 * (1 - my / Math.max(sm.Rext, 1e-9)) : 1;
      var c = side > 0 ? shade(col, depth) : base;
      ctx.strokeStyle = rgba(c, alpha);
      ctx.lineWidth = w;
      ctx.beginPath(); ctx.moveTo(a0[0], a0[1]); ctx.lineTo(a1[0], a1[1]); ctx.stroke();
      if (side < 0 && w > 3) {
        ctx.strokeStyle = rgba(f.highlight, alpha * 0.45);
        ctx.lineWidth = Math.max(1, w * 0.25);
        ctx.beginPath(); ctx.moveTo(a0[0], a0[1] - w * 0.22); ctx.lineTo(a1[0], a1[1] - w * 0.22); ctx.stroke();
      }
    }
  }

  function drawThread(L, tipY, bot, Mc, col, f) {
    var N = 70, cx = L.cx, left = [], right = [], mid = [];
    var fH = fh(S.H), Mn = L.Mn;
    for (var i = 0; i <= N; i++) {
      var s = i / N;                       // 0 at nozzle, 1 at coil
      var h = S.H * (1 - s);               // height above floor
      var fr = fh(h) / fH;                 // 1 at nozzle, 0 at bottom (screen fraction)
      var y = tipY + (bot[1] - tipY) * (1 - fr);
      var q = fr;                          // distance from the bottom along the screen, 0..1
      var t = Math.min(1, q / 0.35); t = t * t * (3 - 2 * t);
      var M = Math.exp(Math.log(Mc) * (1 - t) + Math.log(Mn) * t);
      var r = rAt(S.H - h);
      var w = Math.max(1, 2 * r * M);
      var Lt = 0.22, bend = q < Lt ? Math.pow(1 - q / Lt, 2.2) : 0;
      var x = cx + (bot[0] - cx) * bend;
      left.push([x - w / 2, y]); right.push([x + w / 2, y]); mid.push([x, y, w]);
    }
    var thin = Math.min(1, (2 * phys.a * Mc) / 1.2);
    ctx.fillStyle = rgba(col, f.alpha * Math.max(0.35, thin));
    ctx.beginPath(); ctx.moveTo(left[0][0], left[0][1]);
    for (var j = 1; j <= N; j++) ctx.lineTo(left[j][0], left[j][1]);
    for (var k = N; k >= 0; k--) ctx.lineTo(right[k][0], right[k][1]);
    ctx.closePath(); ctx.fill();
    // highlight
    ctx.strokeStyle = rgba(f.highlight, 0.45); ctx.lineWidth = 1;
    ctx.beginPath();
    for (var m = 0; m <= N; m++) { var px = mid[m][0] - mid[m][2] * 0.22; if (m) ctx.lineTo(px, mid[m][1]); else ctx.moveTo(px, mid[m][1]); }
    ctx.stroke();
    // tracers moving with the local fluid speed
    ctx.fillStyle = rgba(f.highlight, 0.7);
    for (var u = 0; u < tracers.length; u++) {
      var fi = Math.min(N, Math.round(tracers[u] * N));
      var hh = S.H * (1 - fi / N);
      var idx = Math.round(N * (1 - fh(hh) / fH));
      var mm = mid[Math.max(0, Math.min(N, idx))];
      if (mm[2] < 3) continue;
      ctx.beginPath(); ctx.ellipse(mm[0] - mm[2] * 0.15, mm[1], Math.max(0.8, mm[2] * 0.12), Math.max(1.5, mm[2] * 0.35), 0, 0, 6.283); ctx.fill();
    }
  }

  // Nozzle tip width matches the chosen exit diameter, drawn at the same magnification as the
  // thread just below it (Mn), plus thin walls. Stream width at the exit = 2 r0 = D.
  function nozzleTipW(L) { return Math.max(4, S.D * L.Mn) + 3; }
  function drawDispenser(cx, tipY, L, col, f) {
    var bore = Math.max(4, S.D * L.Mn), tipW = bore + 3, bw = L.mobile ? 46 : 64, bh = L.mobile ? 80 : 120;
    bw = Math.max(bw, tipW + 18);
    var neck = Math.min(40, Math.max(22, tipW * 0.8));
    ctx.save();
    // bottle body
    var by = tipY - neck - bh;
    ctx.fillStyle = 'rgba(255,255,255,0.92)'; ctx.strokeStyle = '#8f8778'; ctx.lineWidth = 1.5;
    roundRect(cx - bw / 2, by, bw, bh, 10); ctx.fill(); ctx.stroke();
    // liquid inside (upside-down squeeze bottle)
    ctx.fillStyle = rgba(col, Math.min(1, f.alpha + 0.1));
    roundRect(cx - bw / 2 + 4, by + bh * 0.35, bw - 8, bh * 0.65 - 4, 7); ctx.fill();
    // neck / nozzle taper
    ctx.fillStyle = '#efe9dd'; ctx.strokeStyle = '#8f8778';
    ctx.beginPath();
    var neckTop = Math.max(bw * 0.32, tipW / 2 + 2);
    ctx.moveTo(cx - neckTop, tipY - neck); ctx.lineTo(cx + neckTop, tipY - neck);
    ctx.lineTo(cx + tipW / 2, tipY); ctx.lineTo(cx - tipW / 2, tipY); ctx.closePath(); ctx.fill(); ctx.stroke();
    // nozzle bore (the exit opening) in the fluid's colour, same width as the stream leaving it
    ctx.fillStyle = rgba(col, Math.min(1, f.alpha + 0.1));
    ctx.beginPath(); ctx.moveTo(cx - tipW / 2 + 1, tipY - neck + 1); ctx.lineTo(cx + tipW / 2 - 1, tipY - neck + 1);
    ctx.lineTo(cx + bore / 2, tipY); ctx.lineTo(cx - bore / 2, tipY); ctx.closePath(); ctx.fill();
    ctx.fillStyle = '#6f685c'; ctx.font = '10px system-ui,sans-serif'; ctx.textAlign = 'center';
    ctx.fillText(phys.fluid.short.toUpperCase(), cx, by + bh * 0.22);
    ctx.restore();
  }
  function roundRect(x, y, w, h, r) {
    ctx.beginPath(); ctx.moveTo(x + r, y); ctx.lineTo(x + w - r, y); ctx.quadraticCurveTo(x + w, y, x + w, y + r);
    ctx.lineTo(x + w, y + h - r); ctx.quadraticCurveTo(x + w, y + h, x + w - r, y + h); ctx.lineTo(x + r, y + h);
    ctx.quadraticCurveTo(x, y + h, x, y + h - r); ctx.lineTo(x, y + r); ctx.quadraticCurveTo(x, y, x + r, y); ctx.closePath();
  }

  function drawTop() {
    var s = TS; if (!s) return;
    var f = phys.fluid, col = f.color;
    tctx.setTransform(DPR, 0, 0, DPR, 0, 0);
    tctx.fillStyle = '#fbfaf7'; tctx.fillRect(0, 0, s, s);
    var Mt = 0.36 * s / Math.max(sm.Rext, 1e-6), c = s / 2;
    if (S.end === 'puddle' && sm.rp > 0) {
      tctx.fillStyle = rgba(col, 0.18 + 0.2 * f.alpha);
      tctx.beginPath(); tctx.arc(c, c, Math.min(sm.rp * Mt, 0.47 * s), 0, 6.283); tctx.fill();
    }
    tctx.strokeStyle = 'rgba(0,0,0,.12)'; tctx.lineWidth = 1;
    tctx.beginPath(); tctx.moveTo(c, 6); tctx.lineTo(c, s - 6); tctx.moveTo(6, c); tctx.lineTo(s - 6, c); tctx.stroke();
    var n = trail.length, keep = Math.min(n, Math.round(6 * 2 * Math.PI / DPHI));
    tctx.lineCap = 'round';
    var w = Math.max(1.2, 2 * sm.a * Mt);
    for (var i = Math.max(1, n - keep); i < n; i++) {
      var p0 = trail[i - 1], p1 = trail[i];
      var dx = p1.x - p0.x, dy = p1.y - p0.y;
      if (dx * dx + dy * dy > Math.pow(3 * Math.max(sm.R, sm.a), 2)) continue;
      var age = (n - i) / keep;
      tctx.strokeStyle = rgba(col, Math.max(0.04, (1 - age)) * Math.max(0.55, f.alpha));
      tctx.lineWidth = Math.max(1, 2 * p1.a * Mt);
      tctx.beginPath(); tctx.moveTo(c + p0.x * Mt, c + p0.y * Mt); tctx.lineTo(c + p1.x * Mt, c + p1.y * Mt); tctx.stroke();
    }
    // red dot: where the stream lands now
    var cp = phys.regime === 'none' ? [0, 0] : contactPos();
    tctx.fillStyle = '#e0201b'; tctx.strokeStyle = '#fff'; tctx.lineWidth = 2;
    tctx.beginPath(); tctx.arc(c + cp[0] * Mt, c + cp[1] * Mt, Math.max(4, Math.min(7, w * 0.6)), 0, 6.283); tctx.fill(); tctx.stroke();
    // scale bar
    var sb = niceBar(Mt, s * 0.35);
    tctx.strokeStyle = '#1f2328'; tctx.lineWidth = 2;
    tctx.beginPath(); tctx.moveTo(8, s - 10); tctx.lineTo(8 + sb * Mt, s - 10); tctx.stroke();
    tctx.fillStyle = '#1f2328'; tctx.font = '10px system-ui,sans-serif'; tctx.textAlign = 'left';
    tctx.fillText(barLabel(sb), 8, s - 15);
  }


  function updateStateLine() {
    var el = $('stateLine'), txt = '';
    if (phys.regime === 'IG' && gen.cur) {
      txt = 'Now: ' + gen.cur.label + '. Coexisting states: Ω ≈ ' + sig(phys.OmegaG, 2) + ' and ' + sig(phys.OmegaI, 2) + ' rad/s';
    } else if (phys.regime === 'V') txt = 'Coil radius grows with H, Ω ~ U₀/H';
    else if (phys.regime === 'G') txt = 'Viscous bending balances gravity';
    else if (phys.regime === 'I') txt = 'Viscous bending balances inertia; Ω rises steeply with H';
    if (el.textContent !== txt) el.textContent = txt;
  }

  // ---------- main loop ----------
  function frame(t) {
    if (lastT === null) lastT = t;
    var dt = Math.min(0.05, (t - lastT) / 1000); lastT = t;
    if (needPhys) refresh();
    if (needMap && t - lastMapT > 120) {
      drawRegimeBar();
      needMap = false; lastMapT = t;
    }
    if (!S.paused) { time += dt; step(dt); }
    drawMain(); drawTop(); drawMapMarker(); updateStateLine();
    requestAnimationFrame(frame);
  }

  resize();
  setFluid('honey'); setEnd('puddle');
  refresh();
  requestAnimationFrame(frame);
  window.__rope = { S: S, get phys() { return phys; }, setFluid: setFluid, setEnd: setEnd,
    setH: function (h) { S.H = h; hS.value = sFromH(h); needPhys = true; },
    setQ: function (q) { S.Q = q; qS.value = sFromQ(q); needPhys = true; needMap = true; },
    setD: function (d) { S.D = d; dS.value = sFromD(d); needPhys = true; needMap = true; } };
})();

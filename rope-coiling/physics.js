/* Liquid rope coiling physics model.
 * Main reference: A. Herczynski & M. Lisicki, "Coiling instability in the kitchen",
 *   arXiv:2501.08307 (2025), Eqs. (1)-(6), Table I, Figs. 2-3.
 * Also: N. M. Ribe, "Coiling of viscous jets", Proc. R. Soc. A 460, 3223 (2004);
 *   N. M. Ribe, M. Habibi & D. Bonn, "Liquid rope coiling", Annu. Rev. Fluid Mech. 44, 249 (2012);
 *   M. Maleki et al., "Liquid rope coiling on a solid surface", PRL 93, 214502 (2004).
 * SI units throughout (m, s, kg).
 */
(function (root) {
  'use strict';
  var g = 9.81;

  // Fluid properties. Viscosity and density values are taken from Table I of
  // Herczynski & Lisicki (2025); surface tension is a typical literature value
  // (sugar syrups ~0.07-0.08 N/m) and is negligible for coiling at these viscosities
  // (Bond/capillary effects matter only for ν below ~1e-3 m^2/s), so it is shown but not used.
  var FLUIDS = {
    syrup: {
      name: 'Golden syrup', short: 'Syrup',
      mu: 100,      // Pa·s, room temperature (paper Table I, note c; Ref. 13)
      rho: 1430,    // kg/m^3
      sigma: 0.078, // N/m
      color: [138, 72, 18], alpha: 0.82, highlight: [222, 150, 70],
      note: 'Golden syrup at room temperature (µ ≈ 100 Pa·s, ρ ≈ 1.43 g/cm³).'
    },
    honey: {
      name: 'Honey', short: 'Honey',
      mu: 30,       // Pa·s at 20 °C (paper Table I, note b)
      rho: 1400,
      sigma: 0.075,
      color: [226, 158, 28], alpha: 0.72, highlight: [255, 222, 120],
      note: 'Honey at 20 °C (µ ≈ 30 Pa·s, ρ ≈ 1.40 g/cm³).'
    },
    ketchup: {
      name: 'Ketchup', short: 'Ketchup',
      mu: 100,      // Pa·s, zero-shear-ish effective value at 23 °C (paper Table I, note d; Heinz 60-160 Pa·s)
      rho: 1150,
      sigma: 0.06,
      color: [190, 24, 20], alpha: 1.0, highlight: [240, 90, 80],
      // Ketchup is shear-thinning with a small yield stress (~15-30 Pa). We use an
      // effective viscosity mu_eff = mu0 / (1 + gammaDot/gammaC)^(1-n), with
      // gammaDot ~ U0/r0 at the nozzle, n ≈ 0.3 (typical power-law index for ketchup),
      // and gammaC = 1 1/s, floored at 8 Pa·s. Simplification: the rope itself is treated as Newtonian.
      shearThinning: { n: 0.3, gammaC: 1.0, muMin: 8 },
      note: 'Ketchup is shear-thinning (and has a small yield stress); an effective viscosity is used.'
    }
  };

  var NOZZLE_R = 0.002; // m, radius of the dispenser orifice (4 mm diameter, like a squeeze-bottle tip)

  // Calibration constants (order-one prefactors in the scaling laws). With the 4 mm nozzle and
  // slow pours (Q ≲ 0.1 mL/s) they put the regime boundaries close to the paper's Table I:
  //   honey   G below ≈ 4.4 cm, inertial above ≈ 8.5 cm   (paper: 4 / 8 cm)
  //   syrup   G below ≈ 9 cm,   inertial above ≈ 16 cm    (paper: 8 / 16 cm)
  //   ketchup G below ≈ 8.5 cm, inertial above ≈ 16 cm    (paper: 9 / 18 cm)
  // V: R_V = 0.2 H; G and I prefactors; IG band where 0.8 < R_G/R_I < 1.8 (about a factor 2 in H,
  // as in the paper's 1 < H(g/ν²)^{1/3} < 2); coiling onset when H > 2·(2a) (shorter threads just pile up).
  var C = { V: 0.2, G: 0.55, I: 0.6, igLow: 0.8, igHigh: 1.8, onset: 2.0 };

  function effViscosity(f, Q, r0) {
    r0 = r0 || NOZZLE_R;
    if (!f.shearThinning) return f.mu;
    var st = f.shearThinning;
    var U0 = Q / (Math.PI * r0 * r0);
    var gd = U0 / r0;
    return Math.max(st.muMin, f.mu / Math.pow(1 + gd / st.gammaC, 1 - st.n));
  }

  /* Steady falling thread: mass conservation A·U = Q, and the 1-D momentum balance with
   * Trouton (extensional) viscosity 3ρν, gravity and inertia:
   *     U U' = g + (3ν/A) (A U')'   with A = Q/U
   * which, with w = U'/U, becomes   3ν w' = U w - g/U   (z measured downward).
   * BCs: U(0) = U0 = Q/(π r0²) at the nozzle, and zero axial tension at the bottom, w(H) = 0
   * (the coil itself is under compression). Solved by shooting on w(0).
   * Short threads barely stretch (r ≈ r0, paper Eqs. 4-5); long viscous threads thin as
   * r ∝ (νQ/g)^{1/2}/H (paper Eq. 6); very long threads approach free fall, U → sqrt(U0²+2gz). */
  /* Solved as an integral equation: the axial tension at height z supports the weight of
   * the thread below it minus the momentum flux gained below it (zero tension at the coil):
   *     3ν U'/U = g ∫_z^H dz'/U(z') − (U(H) − U(z))
   * Fixed-point iteration in ln U with damping; capped by free fall. Robust and monotone. */
  function threadProfile(Q, nu, H, N, r0) {
    r0 = r0 || NOZZLE_R;
    N = N || 200;
    var U0 = Q / (Math.PI * r0 * r0);
    var dz = H / N, i, it;
    var U = new Array(N + 1), L = new Array(N + 1), Lnew = new Array(N + 1);
    for (i = 0; i <= N; i++) { U[i] = Math.sqrt(U0 * U0 + 2 * g * i * dz); L[i] = Math.log(U[i]); }
    var Wcum = new Array(N + 1), damp = 0.3, prevRes = Infinity;
    for (it = 0; it < 4000; it++) {
      // weight integral from z to H (trapezoid)
      Wcum[N] = 0;
      for (i = N - 1; i >= 0; i--) Wcum[i] = Wcum[i + 1] + 0.5 * dz * (1 / U[i] + 1 / U[i + 1]);
      Lnew[0] = Math.log(U0);
      var maxd = 0;
      for (i = 1; i <= N; i++) {
        var s0 = Math.max(0, g * Wcum[i - 1] - (U[N] - U[i - 1])) / (3 * nu);
        var s1 = Math.max(0, g * Wcum[i] - (U[N] - U[i])) / (3 * nu);
        Lnew[i] = Lnew[i - 1] + 0.5 * dz * (s0 + s1);
        var cap = 0.5 * Math.log(U0 * U0 + 2 * g * i * dz);
        if (Lnew[i] > cap) Lnew[i] = cap;
      }
      for (i = 0; i <= N; i++) maxd = Math.max(maxd, Math.abs(Lnew[i] - L[i]));
      if (maxd > prevRes) damp = Math.max(0.01, damp * 0.5); else damp = Math.min(0.5, damp * 1.05);
      prevRes = maxd;
      for (i = 0; i <= N; i++) { L[i] += damp * (Lnew[i] - L[i]); U[i] = Math.exp(L[i]); }
      if (maxd < 1e-6) break;
    }
    var prof = [];
    for (i = 0; i <= N; i++) prof.push([i * dz, U[i]]);
    return { U0: U0, U1: U[N], Uff: Math.sqrt(U0 * U0 + 2 * g * H), prof: prof, iters: it };
  }

  /* Coil radius in each regime (Herczynski & Lisicki Eqs. 1-3; Ribe 2004):
   *   viscous:        R_V ~ H
   *   gravitational:  R_G ~ (νQ/g)^{1/4}
   *   inertial:       R_I ~ (ν a²/U1)^{1/3} = (νQ/(π U1²))^{1/3}  -> ν (Q/(g²H⁴))^{1/3} for a stretching thread
   * The rope is laid down at its own speed U1 along a circle of radius R, so Ω = U1/R
   * (kinematic condition), which reproduces Ω_V ~ U0/H, Ω_G ~ (gQ³/(ν a⁸))^{1/4}, Ω_I ~ (H¹⁰g⁵/Q)^{1/3}/ν².
   * Regime selection: the extra force (gravity or inertia) that first becomes comparable to the
   * viscous bending force caps the coil size, so R = min(R_V, R_G, R_I). Where R_G and R_I are
   * comparable the solution is multivalued: inertio-gravitational regime. */
  /* r0 = nozzle (exit) radius, adjustable; default 2 mm (4 mm diameter). */
  function compute(fluidKey, H, Q, r0) {
    r0 = r0 || NOZZLE_R;
    var f = FLUIDS[fluidKey];
    var mu = effViscosity(f, Q, r0);
    var nu = mu / f.rho;
    var tp = threadProfile(Q, nu, H, 0, r0);
    var U1 = tp.U1;
    var a = Math.sqrt(Q / (Math.PI * U1));     // rope radius where it reaches the coil
    var RV = C.V * H;
    var RG = C.G * Math.pow(nu * Q / g, 0.25);
    var RI = C.I * Math.pow(nu * Q / (Math.PI * U1 * U1), 1 / 3);
    var Lg = Math.pow(nu * nu / g, 1 / 3);       // gravity-viscous length (ν²/g)^{1/3}
    var Tg = Math.pow(nu / (g * g), 1 / 3);      // time scale (ν/g²)^{1/3}
    var Hs = H / Lg, Qs = Q * Math.pow(g / Math.pow(nu, 5), 1 / 3);
    var ratio = RG / RI;                         // >1 means inertia caps the coil before gravity
    var regime, R;
    if (RV <= Math.min(RG, RI)) { regime = 'V'; R = RV; }
    else if (ratio < C.igLow) { regime = 'G'; R = RG; }
    else if (ratio > C.igHigh) { regime = 'I'; R = RI; }
    else { regime = 'IG'; R = Math.sqrt(RG * RI); }
    var minR = 1.3 * a;
    var coils = H > C.onset * 2 * a;           // very short threads just pile up (no buckling)
    if (!coils) regime = 'none';
    function clampR(x) { return Math.max(x, minR); }
    R = clampR(R);
    var res = {
      fluid: f, fluidKey: fluidKey, H: H, Q: Q, mu: mu, nu: nu, U0: tp.U0, U1: U1, prof: tp.prof,
      a: a, r0: r0, R: R, Omega: U1 / R, regime: regime, Hs: Hs, Qs: Qs, Os: (U1 / R) * Tg,
      Lg: Lg, Tg: Tg, ratio: ratio,
      RV: RV, RG: clampR(RG), RI: clampR(RI),
      OmegaG: U1 / clampR(RG), OmegaI: U1 / clampR(RI)
    };
    // IG: position within the band, 0 near G side, 1 near I side
    res.igPos = Math.min(1, Math.max(0, Math.log(ratio / C.igLow) / Math.log(C.igHigh / C.igLow)));
    return res;
  }

  // Regime as a function of H for the regime bar (log-spaced heights).
  function regimeAt(fluidKey, Q, H, r0) { return compute(fluidKey, H, Q, r0).regime; }

  // Regime as a function of H for the regime bar (log-spaced heights).
  function regimeMap(fluidKey, Q, Hmin, Hmax, n, r0) {
    var out = [];
    for (var i = 0; i < n; i++) {
      var H = Hmin * Math.pow(Hmax / Hmin, i / (n - 1));
      out.push({ H: H, regime: regimeAt(fluidKey, Q, H, r0) });
    }
    return out;
  }

  /* Contiguous regime bands along the log-height axis between Hmin and Hmax.
   * Sampled, then each boundary is refined by bisection in ln H.
   * Returns [{regime, Hs, He, f0, f1}] with f = fraction along the log axis (0..1). */
  function regimeBands(fluidKey, Q, Hmin, Hmax, r0, n) {
    n = n || 80;
    var lt = Math.log(Hmax / Hmin);
    function H_at(f) { return Hmin * Math.exp(lt * f); }
    var fs = [], rs = [];
    for (var i = 0; i <= n; i++) { fs.push(i / n); rs.push(regimeAt(fluidKey, Q, H_at(i / n), r0)); }
    var bounds = [0];
    for (i = 1; i <= n; i++) {
      if (rs[i] !== rs[i - 1]) {
        var lo = fs[i - 1], hi = fs[i], rl = rs[i - 1];
        for (var k = 0; k < 22; k++) { var mid = 0.5 * (lo + hi); if (regimeAt(fluidKey, Q, H_at(mid), r0) === rl) lo = mid; else hi = mid; }
        bounds.push(0.5 * (lo + hi));
      }
    }
    bounds.push(1);
    var bands = [];
    for (i = 1; i < bounds.length; i++) {
      var fmid = 0.5 * (bounds[i - 1] + bounds[i]);
      bands.push({ regime: regimeAt(fluidKey, Q, H_at(fmid), r0), f0: bounds[i - 1], f1: bounds[i], Hs: H_at(bounds[i - 1]), He: H_at(bounds[i]) });
    }
    // merge accidental neighbours with the same regime
    var out = [];
    bands.forEach(function (b) {
      var last = out[out.length - 1];
      if (last && last.regime === b.regime) { last.f1 = b.f1; last.He = b.He; } else out.push(b);
    });
    return out;
  }

  var api = { FLUIDS: FLUIDS, NOZZLE_R: NOZZLE_R, C: C, g: g, compute: compute, regimeMap: regimeMap, regimeBands: regimeBands,
    threadProfile: threadProfile, effViscosity: effViscosity };
  if (typeof module !== 'undefined' && module.exports) module.exports = api; else root.RopePhysics = api;
})(this);

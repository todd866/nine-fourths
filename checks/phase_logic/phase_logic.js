/**
 * Phase logic: the 16 two-input Boolean rules computed by coupled phase oscillators.
 *
 * Pure simulation core. ES module with no DOM: index.html imports it in the browser and
 * test_phase_logic.mjs imports it under node.
 *
 * Conventions
 * - A bit is a phase read against a pump-locked reference: 0 -> theta = 0, 1 -> theta = pi.
 * - An input oscillator is subharmonically locked 2:1 to a pump, dtheta/dt = -2 Kp sin 2theta.
 *   That potential has two wells, a half turn apart, so the oscillator has two stable
 *   phases. Writing a bit starts the oscillator a quarter turn behind the wanted phase and
 *   lets it relax in.
 * - Every rule is one output oscillator locked to a target phasor, in the pump frame:
 *
 *       dtheta/dt = dOmega - 2 K G sin(theta - T + c)
 *
 *   G is the strength of the target and T its phase.
 *     rotation (the 8 affine rules): G = 1, T = u * theta_a + v * theta_b + s * pi.
 *       Pure phase addition with an optional half turn; XOR is theta_a + theta_b.
 *     locking (the 8 threshold rules): T = 0, G = w0 + w1 cos theta_a + w2 cos theta_b.
 *       The phasors of the two inputs and of a bias oscillator are summed and the output
 *       settles on 0 (G > 0) or pi (G < 0). |G| is 3 when the three agree and 1 when two
 *       stand against one.
 *   c is the detuning trim. A locked Adler oscillator rests arcsin(dOmega / 2K|G|) away
 *   from its target. Inside the tongue that rest phase is trimmed off (c equal to it), so a
 *   locked gate sits exactly on its target; outside the tongue nothing is locked and c = 0.
 * - Integration is fixed-step RK4 with an explicit dt. Phase noise, when sigma > 0, adds
 *   sigma * sqrt(dt) * N(0, 1) radians after each step.
 * - Everything is deterministic given the seed. Each oscillator draws its own stream from
 *   hash32(seed, its coordinates).
 */

export const PI = Math.PI;
export const TAU = 2 * PI;

/** Default settings. Functions take a partial override of these. */
export const DEFAULT_PARAMS = Object.freeze({
  K: 1, // gate coupling
  dOmega: 1, // gate detuning; locking needs |dOmega| <= 2 K
  noise: 0, // phase-noise intensity sigma, radians per sqrt(time)
  seed: 1,
  pumpLock: 1, // coupling of an input oscillator to its pump
  dt: 0.02, // RK4 step
  settleTime: 20 // relaxation before a phase is read
});

export function withDefaults(params = {}) {
  return { ...DEFAULT_PARAMS, ...(params || {}) };
}

// ---------------------------------------------------------------- phases

/** Wrap a phase onto (-pi, pi]. */
export function wrapPhase(theta) {
  const r = theta % TAU;
  if (r <= -PI) return r + TAU;
  if (r > PI) return r - TAU;
  return r;
}

/** The phase carrying a bit: 0 -> 0, 1 -> pi. */
export function phaseOf(bit) {
  return bit ? PI : 0;
}

/** Read a phase as a bit: the nearer of 0 and pi. The margin is the distance to it. */
export function readPhase(theta) {
  const w = Math.abs(wrapPhase(theta));
  const bit = w > PI / 2 ? 1 : 0;
  return { bit, margin: bit ? PI - w : w };
}

// ---------------------------------------------------------------- randomness

/** mulberry32: a seeded 32-bit generator returning floats in [0, 1). */
export function makeRng(seed) {
  let s = seed >>> 0;
  return function rng() {
    s = (s + 0x6d2b79f5) >>> 0;
    let t = s;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function avalanche(x) {
  x = Math.imul(x ^ (x >>> 16), 0x85ebca6b);
  x = Math.imul(x ^ (x >>> 13), 0xc2b2ae35);
  return (x ^ (x >>> 16)) >>> 0;
}

/** Mix integers into one 32-bit word, so each oscillator gets its own stream. */
export function hash32(...ints) {
  let h = 0x811c9dc5;
  for (const v of ints) {
    h = avalanche(h ^ avalanche((v | 0) + 0x9e3779b9));
  }
  return h;
}

/** Standard normal draws (Box-Muller) from a uniform generator. */
export function makeGaussian(rng) {
  let spare = null;
  return function gaussian() {
    if (spare !== null) {
      const value = spare;
      spare = null;
      return value;
    }
    let u = 0;
    while (u <= 1e-12) u = rng();
    const v = rng();
    const r = Math.sqrt(-2 * Math.log(u));
    spare = r * Math.sin(TAU * v);
    return r * Math.cos(TAU * v);
  };
}

// ---------------------------------------------------------------- integration

/** One RK4 step of y' = a - b sin(y + c). */
export function rk4Sin(y, a, b, c, dt) {
  const h = 0.5 * dt;
  const k1 = a - b * Math.sin(y + c);
  const k2 = a - b * Math.sin(y + h * k1 + c);
  const k3 = a - b * Math.sin(y + h * k2 + c);
  const k4 = a - b * Math.sin(y + dt * k3 + c);
  return y + (dt / 6) * (k1 + 2 * k2 + 2 * k3 + k4);
}

/** One RK4 step of y' = -b sin 2y, the 2:1 subharmonic lock to a pump. */
export function rk4Subharmonic(y, b, dt) {
  const h = 0.5 * dt;
  const k1 = -b * Math.sin(2 * y);
  const k2 = -b * Math.sin(2 * (y + h * k1));
  const k3 = -b * Math.sin(2 * (y + h * k2));
  const k4 = -b * Math.sin(2 * (y + dt * k3));
  return y + (dt / 6) * (k1 + 2 * k2 + 2 * k3 + k4);
}

/**
 * Integrate y' = f(y) with fixed-step RK4: round(time / dt) steps of exactly dt.
 * With noise > 0 and an rng, sigma * sqrt(dt) * N(0, 1) is added after each step.
 * With sampleEvery > 0, the state is kept every that many steps (the start included).
 */
export function integrate(f, y0, dt, time, { noise = 0, rng = null, sampleEvery = 0 } = {}) {
  const n = Math.max(1, Math.round(time / dt));
  const noisy = noise > 0 && rng !== null;
  const scale = noisy ? noise * Math.sqrt(dt) : 0;
  const gaussian = noisy ? makeGaussian(rng) : null;
  const samples = sampleEvery > 0 ? [y0] : null;
  const h = 0.5 * dt;
  let y = y0;
  for (let i = 1; i <= n; i++) {
    const k1 = f(y);
    const k2 = f(y + h * k1);
    const k3 = f(y + h * k2);
    const k4 = f(y + dt * k3);
    y += (dt / 6) * (k1 + 2 * k2 + 2 * k3 + k4);
    if (noisy) y += scale * gaussian();
    if (samples && i % sampleEvery === 0) samples.push(y);
  }
  return { y, samples, steps: n, time: n * dt };
}

// ---------------------------------------------------------------- Adler equation

/** The Adler relative-phase rate dphi/dt = dOmega - 2 K sin phi
 * (WeakEntrainment.adlerRate dOmega (2 * K) phi). */
export function adlerRate(dOmega, K, phi) {
  return dOmega - 2 * K * Math.sin(phi);
}

/** Two oscillators lock exactly when |dOmega| <= 2 |K| (TwoOscillatorLock.adler_fixed_point_iff). */
export function isLocked(dOmega, K) {
  return Math.abs(dOmega) <= 2 * Math.abs(K);
}

/** Analytic mean drift rate: 0 inside the tongue, sign(dOmega) sqrt(dOmega^2 - 4 K^2) outside. */
export function adlerMeanDrift(dOmega, K) {
  const excess = dOmega * dOmega - 4 * K * K;
  return excess <= 0 ? 0 : Math.sign(dOmega) * Math.sqrt(excess);
}

/** The phase a locked oscillator rests at, arcsin(dOmega / 2 K); 0 when it is not locked. */
export function lockedPhase(dOmega, K) {
  return isLocked(dOmega, K) && K !== 0 ? Math.asin(dOmega / (2 * K)) : 0;
}

/**
 * Mean phase drift rate measured from a simulation of dphi/dt = dOmega - 2 K sin phi:
 * relax for settleTime, then time a full turn's worth of phase over measureTime.
 */
export function adlerDriftRate(
  dOmega,
  K,
  { dt = 0.05, settleTime = 12, measureTime = 40, noise = 0, seed = 1, phi0 = 0 } = {}
) {
  const noisy = noise > 0;
  const rng = makeRng(hash32(seed, 0xa41e, Math.round(dOmega * 1e4), Math.round(K * 1e4)));
  const settle = integrate((phi) => adlerRate(dOmega, K, phi), phi0, dt, settleTime, {
    noise,
    rng: noisy ? rng : null
  });
  const start = settle.y;
  const run = integrate((phi) => adlerRate(dOmega, K, phi), start, dt, measureTime, {
    noise,
    rng: noisy ? rng : null
  });
  return (run.y - start) / run.time;
}

// ---------------------------------------------------------------- the 16 rules

/** Input pairs in truth-table order: (a, b) = 00, 01, 10, 11. */
export const INPUT_PAIRS = Object.freeze([
  [0, 0],
  [0, 1],
  [1, 0],
  [1, 1]
]);

function pairIndex(a, b) {
  return (a ? 2 : 0) + (b ? 1 : 0);
}

const NAMES = {
  0: '0',
  15: '1',
  3: 'a',
  5: 'b',
  12: 'NOT a',
  10: 'NOT b',
  6: 'XOR',
  9: 'XNOR',
  1: 'a AND b',
  7: 'a OR b',
  14: 'a NAND b',
  8: 'a NOR b',
  13: 'a IMPLIES b',
  2: 'a AND NOT b',
  11: 'b IMPLIES a',
  4: 'NOT a AND b'
};

/** ±1 Walsh coefficients of a rule on the characters 1, a, b, ab (z = (-1)^bit = e^{i theta}). */
export function fourierWeights(truthTable) {
  const xs = [1, 1, -1, -1];
  const ys = [1, -1, 1, -1];
  const signs = truthTable.map((bit) => (bit ? -1 : 1));
  return [
    [1, 1, 1, 1],
    xs,
    ys,
    xs.map((x, i) => x * ys[i])
  ].map((chi) => signs.reduce((sum, s, i) => sum + s * chi[i], 0) / 4);
}

/** Weights (w0, w1, w2) with w0 + w1 x + w2 y < 0 exactly on the 1s of the table (x = cos theta_a). */
function findThresholdWeights(truthTable) {
  const fits = (w) =>
    INPUT_PAIRS.every(([a, b], i) => {
      const g = w[0] + w[1] * (a ? -1 : 1) + w[2] * (b ? -1 : 1);
      return (g < 0 ? 1 : 0) === truthTable[i];
    });
  const values = [-1, 1, 0]; // a missing oscillator comes last
  for (const w0 of values) {
    for (const w1 of values) {
      for (const w2 of values) {
        if (fits([w0, w1, w2])) return [w0, w1, w2];
      }
    }
  }
  throw new Error('truth table is not a threshold rule: ' + truthTable.join(''));
}

function affineFormula(u, v, s) {
  const terms = [];
  if (u) terms.push('θa');
  if (v) terms.push('θb');
  if (s) terms.push('π');
  return terms.length ? terms.join(' + ') : '0';
}

function thresholdFormula(w) {
  const show = (value) => (value < 0 ? '−' : '+');
  return `${w[0] > 0 ? '' : '−'}1 ${show(w[1])} cos θa ${show(w[2])} cos θb`;
}

function buildRules() {
  const rules = [];
  for (let id = 0; id < 16; id++) {
    // The output column for 00, 01, 10, 11 read top to bottom as a binary number.
    const truthTable = INPUT_PAIRS.map(([a, b]) => ((id >> (3 - pairIndex(a, b))) & 1));
    const weight = truthTable.reduce((sum, bit) => sum + bit, 0);
    const rule = {
      index: id,
      id,
      name: NAMES[id],
      truthTable: Object.freeze(truthTable),
      weight,
      fourier: Object.freeze(fourierWeights(truthTable))
    };
    if (weight % 2 === 0) {
      // Affine: out = u*a XOR v*b XOR s, a signed single character.
      let found = null;
      for (let m = 0; m < 8 && !found; m++) {
        const u = (m >> 2) & 1;
        const v = (m >> 1) & 1;
        const s = m & 1;
        const fits = INPUT_PAIRS.every(
          ([a, b], i) => ((u & a) ^ (v & b) ^ s) === truthTable[i]
        );
        if (fits) found = { u, v, s };
      }
      const { u, v, s } = found;
      Object.assign(rule, {
        kind: 'affine',
        monomial: Object.freeze({ u, v, s }),
        formula: affineFormula(u, v, s)
      });
    } else {
      const w = findThresholdWeights(truthTable);
      Object.assign(rule, {
        kind: 'threshold',
        weights: Object.freeze(w),
        formula: thresholdFormula(w)
      });
    }
    rules.push(Object.freeze(rule));
  }
  return Object.freeze(rules);
}

/** The 16 two-input rules. Entry fields: id, name, truthTable (for 00, 01, 10, 11), weight,
 * kind ('affine' | 'threshold'), formula, fourier (±1 coefficients on 1, a, b, ab), and
 * monomial {u, v, s} for affine rules or weights [w0, w1, w2] for threshold rules. */
export const RULES = buildRules();

/** Look a rule up by entry, index, id or name. */
export function toRule(rule) {
  if (rule && typeof rule === 'object' && Number.isInteger(rule.index)) return RULES[rule.index];
  if (typeof rule === 'string') {
    const wanted = rule.toLowerCase().replace(/\s+/g, ' ');
    const hit = RULES.find((r) => r.name.toLowerCase().replace(/\s+/g, ' ') === wanted);
    if (hit) return hit;
  }
  const byId = RULES.find((r) => r.id === rule);
  if (!byId) throw new Error('no such rule: ' + rule);
  return byId;
}

/** The exact output of a rule, without oscillators. */
export function evaluateRule(rule, a, b) {
  return toRule(rule).truthTable[pairIndex(a, b)];
}

// ---------------------------------------------------------------- oscillators

/**
 * The settled phase of an input oscillator locked 2:1 to its pump and written with a bit.
 * It starts a quarter turn behind the wanted phase and relaxes into the nearer well.
 */
export function lockedInput(bit, params = {}) {
  const p = withDefaults(params);
  const run = integrate(
    (theta) => -2 * p.pumpLock * Math.sin(2 * theta),
    phaseOf(bit) - PI / 4,
    p.dt,
    p.settleTime
  );
  return wrapPhase(run.y);
}

/** Strength G, phase T and detuning trim c of a rule's output oscillator. */
export function ruleGate(rule, thetaA, thetaB, params = {}) {
  const p = withDefaults(params);
  const r = toRule(rule);
  let G;
  let T;
  if (r.kind === 'affine') {
    const { u, v, s } = r.monomial;
    G = 1;
    T = wrapPhase(u * thetaA + v * thetaB + s * PI);
  } else {
    const [w0, w1, w2] = r.weights;
    G = w0 + w1 * Math.cos(thetaA) + w2 * Math.cos(thetaB);
    T = 0;
  }
  const strength = 2 * Math.abs(p.K * G);
  const c = strength > 0 && Math.abs(p.dOmega) <= strength ? Math.asin(p.dOmega / strength) : 0;
  return { G, T, c, locked: Math.abs(p.dOmega) <= strength };
}

/**
 * Compute one rule for one input pair with oscillators. Returns the settled output phase,
 * the bit read from it (nearest of 0 and pi), whether that is the true output, and, when
 * params.sampleEvery > 0, the output phase over time (unwrapped).
 */
export function simulateRule(rule, a, b, params = {}) {
  const p = withDefaults(params);
  const r = toRule(rule);
  const inputs = [lockedInput(a, p), lockedInput(b, p)];
  const gate = ruleGate(r, inputs[0], inputs[1], p);
  const start = makeRng(hash32(p.seed, r.index, a, b));
  const theta0 = wrapPhase(gate.T + (start() - 0.5) * TAU);
  const noisy = p.noise > 0;
  const run = integrate(
    (theta) => p.dOmega - 2 * p.K * gate.G * Math.sin(theta - gate.T + gate.c),
    theta0,
    p.dt,
    p.settleTime,
    {
      noise: p.noise,
      rng: noisy ? makeRng(hash32(p.seed, r.index, a, b, 0x6e)) : null,
      sampleEvery: p.sampleEvery > 0 ? p.sampleEvery : 0
    }
  );
  const reading = readPhase(run.y);
  const expected = r.truthTable[pairIndex(a, b)];
  return {
    rule: r,
    a,
    b,
    inputs,
    gate,
    start: theta0,
    phase: wrapPhase(run.y),
    bit: reading.bit,
    margin: reading.margin,
    expected,
    correct: reading.bit === expected,
    samples: run.samples || null
  };
}

/** simulateRule for all 16 rules and all 4 input pairs: rules[ruleIndex][pairIndex]. */
export function simulateAllRules(params = {}) {
  return RULES.map((rule) => INPUT_PAIRS.map(([a, b]) => simulateRule(rule, a, b, params)));
}

// ---------------------------------------------------------------- pyramid

/**
 * The iterated-XOR triangle: Pascal's triangle mod 2. Row 0 is a single 1 and each entry
 * below is the XOR of its two neighbours above, C(n+1, k) = C(n, k-1) XOR C(n, k).
 */
export function xorPyramid(depth) {
  const rows = [];
  let row = Uint8Array.of(1);
  for (let n = 0; n < depth; n++) {
    rows.push(row);
    const next = new Uint8Array(n + 2);
    for (let k = 0; k <= n + 1; k++) {
      next[k] = (k > 0 ? row[k - 1] : 0) ^ (k <= n ? row[k] : 0);
    }
    row = next;
  }
  return rows;
}

/** Integrate one gate's relative phase from phi0: dphi/dt = dOmega - 2 K sin(phi + c).
 * Stops early when it has come to rest (noise-free runs only). */
function settleGate(phi0, dOmega, K, c, dt, steps, scale, gaussian) {
  const a = dOmega;
  const b = 2 * K;
  const h = 0.5 * dt;
  const sixth = dt / 6;
  let y = phi0;
  for (let i = 0; i < steps; i++) {
    const k1 = a - b * Math.sin(y + c);
    const k2 = a - b * Math.sin(y + h * k1 + c);
    const k3 = a - b * Math.sin(y + h * k2 + c);
    const k4 = a - b * Math.sin(y + dt * k3 + c);
    y += sixth * (k1 + 2 * k2 + 2 * k3 + k4);
    if (gaussian) {
      y += scale * gaussian();
    } else if (Math.abs(y) < 1e-10) {
      return 0;
    }
  }
  return y;
}

/**
 * The XOR pyramid done by phase oscillators. The apex is an input oscillator written with 1
 * and a rail of 0s runs down each side, so every edge cell also has two neighbours. Every
 * cell below the apex is an output oscillator locked to the phase sum of its two neighbours
 * above, cell (n, k) having the neighbours (n-1, k-1) and (n-1, k). Its relative phase phi
 * follows dphi/dt = dOmega - 2 K sin(phi + c), from a seeded random start, with the detuning
 * trim c (lockedPhase). Each settled phase is read as a bit.
 *
 * By default (readEachRow) each row is read before the next row is built: a cell locks to the
 * phase sum of its neighbours' read bits. Phase addition is linear, so in a pyramid of raw
 * coupled phases every path from a cell to a descendant adds that cell's phase error: the
 * error doubles each row, and double-precision rounding alone undoes a locked 75-row pyramid.
 * With readEachRow: false the cells couple to the raw phases above, which shows that.
 *
 * Returns { depth, rows, bits, exact, distance, errors, cells, errorFraction }, where
 * rows[n][k] is the simulated phase, bits[n][k] the bit read from it, distance[n][k] the
 * phase's distance from the bit phase it was read as, and exact[n][k] the true bit.
 */
export function oscillatorPyramid(depth, params = {}) {
  const build = beginPyramid(depth, params);
  while (build.built < build.depth - 1) build.nextRow();
  return build.result();
}

/** An oscillator pyramid under construction, one row at a time (see oscillatorPyramid):
 * call nextRow() depth - 1 times, then result(). Rows built so far are in `rows` and `bits`. */
export function beginPyramid(depth, params = {}) {
  const p = withDefaults({ readEachRow: true, ...params });
  const n = Math.max(1, Math.floor(depth));
  const steps = Math.max(1, Math.round(p.settleTime / p.dt));
  const c = lockedPhase(p.dOmega, p.K);
  const noisy = p.noise > 0;
  const scale = noisy ? p.noise * Math.sqrt(p.dt) : 0;
  const exact = xorPyramid(n);
  const rows = new Array(n);
  const bits = new Array(n);
  const distance = new Array(n);
  const apexReading = readPhase(lockedInput(1, p));
  rows[0] = Float64Array.of(phaseOf(apexReading.bit));
  bits[0] = Uint8Array.of(apexReading.bit);
  distance[0] = Float32Array.of(apexReading.margin);
  return {
    depth: n,
    built: 0,
    rows,
    bits,
    nextRow() {
      const row = this.built + 1;
      if (row >= n) return;
      const above = p.readEachRow ? bits[row - 1] : rows[row - 1];
      // The phase of neighbour j above, or the rail's 0 when j is outside the row.
      const neighbour = (j) =>
        j < 0 || j >= above.length ? 0 : p.readEachRow ? phaseOf(above[j]) : above[j];
      const phases = new Float64Array(row + 1);
      const read = new Uint8Array(row + 1);
      const dist = new Float32Array(row + 1);
      for (let k = 0; k <= row; k++) {
        const start = makeRng(hash32(p.seed, row, k));
        const phi = settleGate(
          (start() - 0.5) * TAU,
          p.dOmega,
          p.K,
          c,
          p.dt,
          steps,
          scale,
          noisy ? makeGaussian(makeRng(hash32(p.seed, row, k, 0x6e))) : null
        );
        // Neighbours above: the left one is the rail when k = 0, the right one when k = row.
        const theta = wrapPhase(neighbour(k - 1) + neighbour(k) + phi);
        const reading = readPhase(theta);
        phases[k] = theta;
        read[k] = reading.bit;
        dist[k] = reading.margin;
      }
      rows[row] = phases;
      bits[row] = read;
      distance[row] = dist;
      this.built = row;
    },
    result() {
      return finishPyramid(n, rows, bits, distance, exact);
    }
  };
}

/** Count wrong readings of a finished pyramid. */
export function finishPyramid(depth, rows, bits, distance, exact) {
  let errors = 0;
  let cells = 0;
  for (let row = 0; row < depth; row++) {
    cells += row + 1;
    for (let k = 0; k <= row; k++) if (bits[row][k] !== exact[row][k]) errors++;
  }
  return {
    depth,
    rows,
    bits,
    exact,
    distance,
    errors,
    cells,
    errorFraction: cells ? errors / cells : 0
  };
}

/** The error fraction of an n-row oscillator pyramid, for plots against K. */
export function pyramidErrorFraction(depth, params = {}) {
  return oscillatorPyramid(depth, params).errorFraction;
}

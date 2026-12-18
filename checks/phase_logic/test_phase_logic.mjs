// Node checks for checks/phase_logic/phase_logic.js. Run: node --test checks/phase_logic/test_phase_logic.mjs
import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { dirname, join } from 'node:path';
import { buildBrowserBundle } from './build_browser.mjs';
import {
  DEFAULT_PARAMS,
  INPUT_PAIRS,
  PI,
  RULES,
  TAU,
  adlerDriftRate,
  adlerMeanDrift,
  adlerRate,
  evaluateRule,
  hash32,
  isLocked,
  lockedInput,
  lockedPhase,
  makeRng,
  oscillatorPyramid,
  phaseOf,
  readPhase,
  ruleGate,
  simulateRule,
  wrapPhase,
  xorPyramid
} from './phase_logic.js';

test('phase_logic.browser.js matches build_browser.mjs', () => {
  const dir = dirname(fileURLToPath(import.meta.url));
  const onDisk = readFileSync(join(dir, 'phase_logic.browser.js'), 'utf8');
  assert.equal(onDisk, buildBrowserBundle());
});

const close = (actual, expected, tolerance, message) =>
  assert.ok(Math.abs(actual - expected) <= tolerance, `${message}: ${actual} vs ${expected} (tol ${tolerance})`);

/** Two phases agree when they differ by a whole turn (a phase resting at -pi is the phase pi). */
const samePhase = (actual, expected, tolerance, message) =>
  close(Math.abs(wrapPhase(actual - expected)), 0, tolerance, message);

/** Binomial coefficient mod 2 by exact integer arithmetic, independent of the pyramid code. */
function binomialParity(n, k) {
  let c = 1n;
  for (let i = 1; i <= k; i++) c = (c * BigInt(n - k + i)) / BigInt(i);
  return Number(c & 1n);
}

const pairLabel = (a, b) => `a=${a} b=${b}`;
const pyramidParams = { dOmega: 1, dt: 0.05, settleTime: 16 };

/** First row of a pyramid with a wrong reading, or null. */
function firstWrongRow(run) {
  for (let n = 0; n < run.depth; n++) {
    if (run.bits[n].some((bit, k) => bit !== run.exact[n][k])) return n;
  }
  return null;
}

/** Largest distance, over a row, between a simulated phase and the true bit phase. */
function rowDeviation(run, n) {
  let worst = 0;
  for (let k = 0; k <= n; k++) {
    worst = Math.max(worst, Math.abs(wrapPhase(run.rows[n][k] - phaseOf(run.exact[n][k]))));
  }
  return worst;
}

const bitsOf = (run) => run.bits.map((row) => [...row]);
const phasesOf = (run) => run.rows.map((row) => [...row]);

test('phases wrap, and read as the nearer of 0 and pi', () => {
  close(wrapPhase(3 * PI), PI, 1e-12, '3pi wraps to pi');
  close(wrapPhase(-PI), PI, 1e-12, '-pi wraps to pi');
  close(wrapPhase(0.3 + 17 * TAU), 0.3, 1e-9, 'unwrapped by whole turns');
  assert.equal(phaseOf(0), 0);
  assert.equal(phaseOf(1), PI);
  assert.deepEqual(
    [readPhase(0.2), readPhase(PI - 0.2), readPhase(PI / 2 - 0.01), readPhase(-2)].map((r) => r.bit),
    [0, 1, 0, 1]
  );
  close(readPhase(0.2).margin, 0.2, 1e-12, 'margin is the distance to the bit phase');
  close(readPhase(PI - 0.2).margin, 0.2, 1e-12, 'margin near pi');
});

test('the 16 rules are all distinct and named', () => {
  assert.equal(RULES.length, 16);
  assert.deepEqual([...RULES].map((r) => r.id).sort((x, y) => x - y), [...Array(16).keys()]);
  assert.equal(new Set(RULES.map((r) => r.truthTable.join(''))).size, 16);
  assert.equal(new Set(RULES.map((r) => r.name)).size, 16);
  for (const r of RULES) {
    INPUT_PAIRS.forEach(([a, b], i) => assert.equal(r.truthTable[i], (r.id >> (3 - i)) & 1, `${r.name} column`));
  }
  assert.deepEqual(RULES[6].truthTable, [0, 1, 1, 0], 'XOR is rule 6');
  assert.deepEqual(RULES[1].truthTable, [0, 0, 0, 1], 'AND is rule 1');
  assert.equal(RULES[9].name, 'XNOR');
});

test('exactly 8 rules are affine, and they are the ones with even truth-table weight', () => {
  const affine = RULES.filter((r) => r.kind === 'affine');
  const threshold = RULES.filter((r) => r.kind === 'threshold');
  assert.equal(affine.length, 8);
  assert.equal(threshold.length, 8);
  for (const r of affine) {
    assert.equal(r.weight % 2, 0, `${r.name} has even weight`);
    // An affine rule is a signed single character: one ±1 Walsh coefficient, the rest zero.
    const nonzero = r.fourier.filter((c) => c !== 0);
    assert.equal(nonzero.length, 1, `${r.name} is a single character`);
    assert.equal(Math.abs(nonzero[0]), 1, `${r.name} coefficient is ±1`);
  }
  for (const r of threshold) {
    assert.equal(r.weight % 2, 1, `${r.name} has odd weight`);
    // Its Fourier weight is spread over all four characters.
    assert.deepEqual(r.fourier.map((c) => Math.abs(c)), [0.5, 0.5, 0.5, 0.5], `${r.name} uses all four characters`);
  }
  assert.deepEqual(
    affine.map((r) => r.name),
    ['0', 'a', 'b', 'XOR', 'XNOR', 'NOT b', 'NOT a', '1']
  );
});

test('each rule phase formula gives its truth table', () => {
  for (const r of RULES) {
    for (const [a, b] of INPUT_PAIRS) {
      const thetaA = phaseOf(a);
      const thetaB = phaseOf(b);
      let out;
      if (r.kind === 'affine') {
        const { u, v, s } = r.monomial;
        out = readPhase(u * thetaA + v * thetaB + s * PI).bit;
      } else {
        const [w0, w1, w2] = r.weights;
        out = w0 + w1 * Math.cos(thetaA) + w2 * Math.cos(thetaB) < 0 ? 1 : 0;
      }
      assert.equal(out, evaluateRule(r, a, b), `${r.name}, ${pairLabel(a, b)}`);
    }
    // Every threshold rule is a majority of three unit phasors: a bias and the two inputs.
    if (r.kind === 'threshold') assert.deepEqual(r.weights.map((w) => Math.abs(w)), [1, 1, 1], r.name);
  }
  assert.deepEqual({ ...RULES[6].monomial }, { u: 1, v: 1, s: 0 }, 'XOR is the phase sum, no half turn');
  assert.deepEqual({ ...RULES[9].monomial }, { u: 1, v: 1, s: 1 }, 'XNOR is the phase sum and a half turn');
  assert.deepEqual({ ...RULES[0].monomial }, { u: 0, v: 0, s: 0 }, '0 is no phase');
  assert.deepEqual({ ...RULES[15].monomial }, { u: 0, v: 0, s: 1 }, '1 is a half turn');
});

test('all 16 rules give the correct truth table at default parameters', () => {
  assert.deepEqual(
    [DEFAULT_PARAMS.K, DEFAULT_PARAMS.dOmega, DEFAULT_PARAMS.noise],
    [1, 1, 0],
    'the defaults this test is about'
  );
  let simulated = 0;
  for (const rule of RULES) {
    for (const [a, b] of INPUT_PAIRS) {
      const run = simulateRule(rule, a, b);
      assert.equal(run.correct, true, `${rule.name}, ${pairLabel(a, b)}: read ${run.bit}`);
      samePhase(run.phase, phaseOf(run.expected), 1e-6, `${rule.name}, ${pairLabel(a, b)} rests on the bit phase`);
      samePhase(run.inputs[0], phaseOf(a), 1e-9, 'input a rests on its bit phase');
      samePhase(run.inputs[1], phaseOf(b), 1e-9, 'input b rests on its bit phase');
      simulated++;
    }
  }
  assert.equal(simulated, 64);
});

test('input oscillators have two stable phases a half turn apart', () => {
  close(lockedInput(0), 0, 1e-9, 'bit 0 rests at 0');
  close(lockedInput(1), PI, 1e-9, 'bit 1 rests at pi');
  // A weaker pump lock still reaches the same two phases, only more slowly.
  close(lockedInput(0, { pumpLock: 0.1, settleTime: 200 }), 0, 1e-6, 'weak lock, bit 0');
  close(lockedInput(1, { pumpLock: 0.1, settleTime: 200 }), PI, 1e-6, 'weak lock, bit 1');
});

test('rotation gates add phases; locking gates sum three phasors', () => {
  const xor = RULES[6];
  assert.deepEqual(ruleGate(xor, 0, PI), { G: 1, T: PI, c: Math.asin(0.5), locked: true }, 'XOR target is theta_a + theta_b');
  close(ruleGate(RULES[9], 0, PI).T, 0, 1e-12, 'XNOR adds a half turn');
  samePhase(ruleGate(RULES[12], 0.4, PI).T, PI + 0.4, 1e-12, 'NOT a is a + pi');
  // AND is 1 + cos(theta_a) + cos(theta_b), the sum of the bias phasor and the two input
  // phasors: magnitude 3 when all three point the same way, 1 when two stand against one.
  assert.equal(ruleGate(RULES[1], 0, 0).G, 3, 'AND, both inputs 0: unanimous, output 0');
  assert.equal(ruleGate(RULES[1], PI, PI).G, -1, 'AND, both inputs 1: two against one, output pi');
  assert.equal(ruleGate(RULES[1], 0, PI).G, 1, 'AND, one input 1: two against one, output 0');
  assert.equal(ruleGate(RULES[7], PI, PI).G, -3, 'OR, both inputs 1: unanimous, output pi');
  assert.equal(ruleGate(RULES[7], 0, 0).G, 1, 'OR, both inputs 0: two against one, output 0');
  // A unanimous locking gate keeps its lock at three times the detuning that unlocks a
  // two-against-one one: its coupling is 2K|G| = 6K against 2K.
  const wide = { K: 0.3, dOmega: 1 };
  assert.equal(ruleGate(RULES[1], 0, 0, wide).locked, true, 'unanimous: |dw| <= 6K');
  assert.equal(ruleGate(RULES[1], PI, PI, wide).locked, false, 'two against one: |dw| > 2K');
  assert.equal(ruleGate(xor, 0, PI, wide).locked, false, 'rotation gate: |dw| > 2K');
  for (const rule of RULES.filter((r) => r.kind === 'threshold')) {
    const magnitudes = INPUT_PAIRS.map(([a, b]) => Math.abs(ruleGate(rule, phaseOf(a), phaseOf(b)).G));
    assert.deepEqual([...magnitudes].sort(), [1, 1, 1, 3], `${rule.name}: one unanimous input pair`);
  }
});

test('the Adler drift rate is about 0 inside the tongue and sqrt(dw^2 - 4K^2) outside', () => {
  // The measured rate is an average over measureTime, so it carries the unfinished slip
  // period at the end of the window: an error of order 1 / measureTime.
  const fine = { dt: 0.02, settleTime: 30, measureTime: 240 };
  const locked = [
    [1, 1],
    [1, 0.65],
    [-1, 0.8],
    [0.5, 0.4],
    [2, 1.2]
  ];
  for (const [dw, K] of locked) {
    assert.equal(isLocked(dw, K), true, `(${dw}, ${K}) is locked`);
    assert.equal(adlerMeanDrift(dw, K), 0);
    close(adlerDriftRate(dw, K, fine), 0, 2e-3, `locked drift at dw=${dw} K=${K}`);
  }
  const slipping = [
    [1, 0.2],
    [1, 0.4],
    [-1, 0.3],
    [2, 0.5],
    [1.5, 0.6],
    [0.8, 0.05]
  ];
  for (const [dw, K] of slipping) {
    assert.equal(isLocked(dw, K), false, `(${dw}, ${K}) is unlocked`);
    const analytic = adlerMeanDrift(dw, K);
    close(analytic, Math.sign(dw) * Math.sqrt(dw * dw - 4 * K * K), 1e-12, 'analytic formula');
    close(adlerDriftRate(dw, K, fine), analytic, 0.01 * Math.abs(dw), `slipping drift at dw=${dw} K=${K}`);
  }
  // The step size is not what limits it: dt from 0.0125 to 0.1 give the same rate.
  const rates = [0.0125, 0.025, 0.05, 0.1].map((dt) => adlerDriftRate(1, 0.4, { dt, settleTime: 20, measureTime: 240 }));
  close(Math.max(...rates) - Math.min(...rates), 0, 1e-6, 'step-size independence');
  // The window is: 0.018 off over 60 time units, 0.005 off over 240.
  const coarse = Math.abs(adlerDriftRate(1, 0.4, { dt: 0.05, settleTime: 20, measureTime: 60 }) - adlerMeanDrift(1, 0.4));
  assert.ok(coarse < 0.05, `60-unit window: off by ${coarse}`);
  // On the boundary the rate is zero from both sides.
  assert.equal(adlerMeanDrift(1, 0.5), 0);
  assert.equal(adlerRate(1, 0.5, PI / 2), 0, 'the rate field itself');
  close(lockedPhase(1, 1), Math.asin(0.5), 1e-12, 'rest phase inside the tongue');
  assert.equal(lockedPhase(1, 0.25), 0, 'no rest phase outside the tongue');
});

test('the XOR pyramid is Pascal\'s triangle mod 2', () => {
  for (const depth of [1, 2, 7, 64, 128]) {
    const rows = xorPyramid(depth);
    assert.equal(rows.length, depth);
    for (let n = 0; n < depth; n++) {
      assert.equal(rows[n].length, n + 1, `row ${n} length`);
      for (let k = 0; k <= n; k++) {
        assert.equal(rows[n][k], binomialParity(n, k), `C(${n},${k}) mod 2`);
      }
    }
  }
  assert.deepEqual([...xorPyramid(5).at(-1)], [1, 0, 0, 0, 1], 'row 4');
  // By Lucas's theorem row n has a 1 exactly where k has no bit outside n's: 15 = 1111b is all
  // ones, and 16 = 10000b is a single pair.
  assert.deepEqual([...xorPyramid(16).at(-1)], Array(16).fill(1), 'row 15 is all ones');
  assert.deepEqual(
    [...xorPyramid(17).at(-1)],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    'row 16 is a single pair of 1s'
  );
});

test('the oscillator pyramid is exact well inside the tongue and breaks well outside it', () => {
  const dOmega = 1; // locking threshold K = |dw| / 2 = 0.5
  const locked = oscillatorPyramid(64, { ...pyramidParams, dOmega, K: 2 });
  assert.equal(locked.errors, 0, `K = 2: ${locked.errors} wrong of ${locked.cells}`);
  assert.equal(locked.errorFraction, 0);
  assert.equal(locked.cells, (64 * 65) / 2);
  assert.deepEqual(bitsOf(locked), bitsOf({ bits: locked.exact }), 'every reading is the true bit');
  for (let k = 0; k < 64; k++) samePhase(locked.rows[63][k], phaseOf(locked.exact[63][k]), 1e-6, 'rests on the bit phase');
  const smallNoise = oscillatorPyramid(64, { ...pyramidParams, dOmega, K: 2, noise: 0.1 });
  assert.equal(smallNoise.errors, 0, `K = 2 with small noise: ${smallNoise.errors} wrong`);
  assert.equal(oscillatorPyramid(64, { ...pyramidParams, dOmega: 0.3, K: 1.2 }).errors, 0, 'coupling 8x threshold');
  assert.equal(oscillatorPyramid(128, { ...pyramidParams, dOmega, K: 1 }).errors, 0, 'default K, 128 rows');
  // With no detuning every coupling locks, but a gate relaxes at rate 2K and is given
  // settleTime: coupling too weak to settle in that time is locked and still wrong.
  assert.equal(oscillatorPyramid(32, { ...pyramidParams, dOmega: 0, K: 0.5 }).errors, 0, 'dw = 0, K = 0.5');
  assert.equal(isLocked(0, 0.05), true, 'dw = 0, K = 0.05 is inside the tongue');
  assert.ok(oscillatorPyramid(32, { ...pyramidParams, dOmega: 0, K: 0.05 }).errors > 0, 'but far too slow to settle');
  assert.equal(oscillatorPyramid(32, { ...pyramidParams, dOmega: 0, K: 0.05, settleTime: 400 }).errors, 0, 'given time, it settles');

  for (const K of [0, 0.02, 0.1, 0.45]) {
    const run = oscillatorPyramid(48, { ...pyramidParams, dOmega, K });
    assert.ok(run.errors > 0, `K = ${K}: errors appear (${run.errors} of ${run.cells})`);
    assert.ok(
      run.errorFraction > 0.35 && run.errorFraction < 0.6,
      `K = ${K}: about half the cells read wrong, got ${run.errorFraction}`
    );
    // The apex is an input and is never wrong.
    assert.equal(run.bits[0][0], 1);
  }
  // Strong enough noise throws even a locked gate out of its well.
  assert.ok(oscillatorPyramid(48, { ...pyramidParams, dOmega, K: 1, noise: 1.5 }).errors > 0, 'noise breaks a locked pyramid');
});

test('reading each row is what keeps a deep pyramid exact', () => {
  // Phase addition is linear. Coupling straight to the raw phases above, every path down
  // from a cell adds that cell's phase error, so the largest error doubles each row.
  const raw = { ...pyramidParams, dOmega: 1, K: 4, readEachRow: false };
  const run = oscillatorPyramid(128, raw);
  assert.ok(run.errors > 0, `raw-phase pyramid: ${run.errors} wrong of ${run.cells}`);
  const first = firstWrongRow(run);
  assert.ok(first >= 60 && first <= 90, `first wrong row ${first}`);
  const growth = rowDeviation(run, first - 4) / rowDeviation(run, first - 12);
  assert.ok(growth > 150 && growth < 400, `the error grows about 2^8 = 256x over 8 rows, got ${growth}`);
  // With strong coupling the seed is one unit in the last place of a full turn, so no settle
  // time moves the collapse: double precision alone cannot carry 128 unread rows.
  for (const settleTime of [30, 60]) {
    const longer = oscillatorPyramid(128, { ...raw, settleTime });
    assert.ok(longer.errors > 0, `settle ${settleTime}: still wrong`);
    assert.equal(firstWrongRow(longer), first, `settle ${settleTime}: the same row collapses`);
  }
  // With the default coupling the seed is the gates' own leftover phase, and it collapses sooner.
  const weaker = oscillatorPyramid(128, { ...raw, K: 1 });
  assert.ok(firstWrongRow(weaker) < first, `K = 1 collapses at row ${firstWrongRow(weaker)}, before ${first}`);
  // Reading each row, the same gates hold the pattern at any depth.
  assert.equal(oscillatorPyramid(128, { ...raw, readEachRow: true }).errors, 0);
  assert.equal(oscillatorPyramid(128, { ...pyramidParams, dOmega: 1, K: 1 }).errors, 0);
});

test('pyramids are deterministic in the seed and the seed matters', () => {
  const p = { ...pyramidParams, dOmega: 1, K: 0.1 };
  const first = oscillatorPyramid(32, { ...p, seed: 7 });
  const again = oscillatorPyramid(32, { ...p, seed: 7 });
  const other = oscillatorPyramid(32, { ...p, seed: 8 });
  assert.deepEqual(bitsOf(again), bitsOf(first), 'same seed, same readings');
  assert.deepEqual(phasesOf(again), phasesOf(first), 'same seed, same phases');
  assert.notDeepEqual(bitsOf(other), bitsOf(first), 'other seed, other readings');
  assert.equal(oscillatorPyramid(32, { ...pyramidParams, dOmega: 1, K: 2, seed: 9 }).errors, 0, 'locked is exact whatever the seed');
  const noisy = { ...pyramidParams, dOmega: 1, K: 2, noise: 0.2, seed: 3 };
  assert.deepEqual(phasesOf(oscillatorPyramid(24, noisy)), phasesOf(oscillatorPyramid(24, noisy)), 'noise is seeded');
});

test('outside the tongue the rules stop computing their truth tables', () => {
  // K = 0.1 with dw = 1: no gate is locked, and the readings are no longer the truth tables.
  const runs = RULES.map((rule) => INPUT_PAIRS.map(([a, b]) => simulateRule(rule, a, b, { K: 0.1 })));
  const wrong = runs.flat().filter((run) => !run.correct).length;
  assert.ok(wrong >= 8, `${wrong} of 64 readings wrong at K = 0.1`);
  // Just inside the tongue everything is still right: the detuning trim holds the gates on target.
  for (const rule of RULES) {
    for (const [a, b] of INPUT_PAIRS) {
      const run = simulateRule(rule, a, b, { K: 0.6 });
      assert.equal(run.correct, true, `${rule.name}, ${pairLabel(a, b)} at K = 0.6`);
    }
  }
});

test('the seeded streams are repeatable and spread out', () => {
  const a = makeRng(hash32(1, 3, 4));
  const b = makeRng(hash32(1, 3, 4));
  const c = makeRng(hash32(1, 3, 5));
  assert.deepEqual([a(), a(), a()], [b(), b(), b()], 'same seed, same draws');
  assert.notEqual(a(), c(), 'another cell, another draw');
  const cells = 4096;
  let sum = 0;
  let lag = 0;
  let previous = 0.5;
  for (let row = 1, seen = 0; seen < cells; row++) {
    for (let k = 0; k <= row && seen < cells; k++, seen++) {
      const u = makeRng(hash32(1, row, k))();
      sum += u;
      if (seen > 0) lag += (u - 0.5) * (previous - 0.5);
      previous = u;
    }
  }
  close(sum / cells, 0.5, 0.02, 'mean of the gate start phases');
  close(lag / (cells - 1), 0, 0.02, 'neighbouring gates are uncorrelated');
});

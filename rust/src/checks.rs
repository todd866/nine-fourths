//! Exact algebraic verification checks (a) through (i).
//!
//! Every check tests the exact stated mathematical claim with zero tolerance.
//! On failure, checks return a descriptive error containing the offending
//! dimension, index sets, basis pair, expected value, and observed value.

use crate::fp::Fp;
use crate::mat::Mat;
use crate::operators::{b_prime_with_laps, SphereOpsMod, SphereOpsRat, TorusOpsRat};
use crate::rat::Rat;
use crate::rng::SplitMix64;

#[derive(Clone, Debug)]
pub struct Counterexample {
    pub n: usize,
    pub set_i: Vec<usize>,
    pub set_j: Vec<usize>,
    pub set_k: Vec<usize>,
    pub i: usize,
    pub j: usize,
    pub j2: usize,
    pub k: usize,
    pub i2: usize,
    pub k2: usize,
    pub expected: Rat,
    pub got: Rat,
}

#[derive(Clone, Debug)]
pub struct BlockReport {
    pub n: usize,
    pub len_i: usize,
    pub len_j: usize,
    pub len_k: usize,
    pub pairs: usize,
}

pub fn cyclic_dist(a: usize, b: usize, n: usize) -> usize {
    let d1 = (a + n - b) % n;
    let d2 = (b + n - a) % n;
    d1.min(d2)
}

/// Check (a): su(2) commutation relations, Lap(I) = 0, and eigenvalue l(l+1) on (S+)^l
/// for l = 1..=4 (with (S+)^l verified nonzero for l < N).
pub fn check_sphere_su2(n: usize) -> Result<usize, String> {
    let ops = SphereOpsRat::new(n);

    // [S3, S+] == S+
    if Mat::comm(&ops.s3, &ops.sp) != ops.sp {
        return Err(format!("N={n}: su(2) relation [S3, S+] = S+ failed"));
    }
    // [S3, S-] == -S-
    if Mat::comm(&ops.s3, &ops.sm) != ops.sm.scale(Rat::NEG_ONE) {
        return Err(format!("N={n}: su(2) relation [S3, S-] = -S- failed"));
    }
    // [S+, S-] == 2 * S3
    if Mat::comm(&ops.sp, &ops.sm) != ops.s3.scale(Rat::from_int(2)) {
        return Err(format!("N={n}: su(2) relation [S+, S-] = 2*S3 failed"));
    }

    // Lap(I) == 0
    let ident = Mat::identity(n);
    if !ops.lap(&ident).is_zero() {
        return Err(format!("N={n}: Lap(I) != 0"));
    }

    // Lap((S+)^l) == l(l+1) (S+)^l for l = 1..=4.
    let mut p = ops.sp.clone();
    let mut nonzero_checked = 0usize;
    for l in 1..=4usize {
        let eig = Rat::from_int((l * (l + 1)) as i128);
        if l < n {
            if p.is_zero() {
                return Err(format!("N={n}, l={l}: (S+)^l unexpectedly zero"));
            }
            nonzero_checked += 1;
        }
        let lhs = ops.lap(&p);
        let rhs = p.scale(eig);
        if lhs != rhs {
            return Err(format!(
                "N={n}, l={l}: eigenvalue check Lap((S+)^{l}) == {eig}*(S+)^{l} failed"
            ));
        }
        p = Mat::mul(&p, &ops.sp);
    }
    Ok(nonzero_checked)
}

/// Core sphere B' block checker for arbitrary index sets (I, J, K).
/// Returns Ok(pairs_checked) if every basis pair matches the stated claim,
/// or Err(Counterexample) at the first mismatch.
pub fn verify_sphere_sets(
    ops: &SphereOpsRat,
    set_i: &[usize],
    set_j: &[usize],
    set_k: &[usize],
) -> Result<usize, Counterexample> {
    let n = ops.n;
    // Precompute C = E_{j', k} and Lap(C) for all (j', k) in J x K.
    let mut c_mats: Vec<(usize, usize, Mat<Rat>, Mat<Rat>)> =
        Vec::with_capacity(set_j.len() * set_k.len());
    for &j2 in set_j {
        for &k in set_k {
            let c = Mat::unit(n, j2, k);
            let lc = ops.lap(&c);
            c_mats.push((j2, k, c, lc));
        }
    }

    let two = Rat::from_int(2);
    let mut pairs = 0usize;
    for &i in set_i {
        for &j in set_j {
            let a = Mat::unit(n, i, j);
            let la = ops.lap(&a);
            for (j2, k, c, lc) in &c_mats {
                let bp = b_prime_with_laps(&a, &la, c, lc);
                for &i2 in set_i {
                    for &k2 in set_k {
                        let want = if j == *j2 && i2 == i && k2 == *k {
                            two * ops.m[j] * (ops.m[i] - ops.m[*k])
                        } else {
                            Rat::ZERO
                        };
                        let got = bp.get(i2, k2);
                        if got != want {
                            return Err(Counterexample {
                                n,
                                set_i: set_i.to_vec(),
                                set_j: set_j.to_vec(),
                                set_k: set_k.to_vec(),
                                i,
                                j,
                                j2: *j2,
                                k: *k,
                                i2,
                                k2,
                                expected: want,
                                got,
                            });
                        }
                    }
                }
                pairs += 1;
            }
        }
    }
    Ok(pairs)
}

fn format_counterexample(label: &str, ce: &Counterexample) -> String {
    format!(
        "{label} mismatch at N={}: I={:?} J={:?} K={:?}, basis (i={}, j={}, j'={}, k={}), entry ({}, {}): expected {}, got {}",
        ce.n, ce.set_i, ce.set_j, ce.set_k, ce.i, ce.j, ce.j2, ce.k, ce.i2, ce.k2, ce.expected, ce.got
    )
}

/// Check (b): sphere claim on residue classes I, J, K = 0, 1, 2 mod 3.
pub fn check_sphere_residue(n: usize) -> Result<BlockReport, String> {
    let ops = SphereOpsRat::new(n);
    let set_i: Vec<usize> = (0..n).filter(|i| i % 3 == 0).collect();
    let set_j: Vec<usize> = (0..n).filter(|i| i % 3 == 1).collect();
    let set_k: Vec<usize> = (0..n).filter(|i| i % 3 == 2).collect();
    let pairs = verify_sphere_sets(&ops, &set_i, &set_j, &set_k)
        .map_err(|ce| format_counterexample("sphere-residue", &ce))?;
    Ok(BlockReport {
        n,
        len_i: set_i.len(),
        len_j: set_j.len(),
        len_k: set_k.len(),
        pairs,
    })
}

/// Validate sphere hypothesis: I, J, K pairwise disjoint and J has no two adjacent indices.
pub fn assert_sphere_hypothesis(n: usize, set_i: &[usize], set_j: &[usize], set_k: &[usize]) {
    assert!(!set_i.is_empty() && !set_j.is_empty() && !set_k.is_empty());
    let mut seen = vec![0u8; n];
    for &x in set_i {
        assert!(x < n && seen[x] == 0);
        seen[x] = 1;
    }
    for &x in set_j {
        assert!(x < n && seen[x] == 0);
        seen[x] = 2;
    }
    for &x in set_k {
        assert!(x < n && seen[x] == 0);
        seen[x] = 3;
    }
    for &a in set_j {
        for &b in set_j {
            if a != b {
                assert!(a.abs_diff(b) > 1, "J contains adjacent indices {a} and {b}");
            }
        }
    }
}

/// Sample a random valid triple (I, J, K) satisfying the sphere hypothesis for N >= 4.
pub fn sample_sphere_triple(n: usize, rng: &mut SplitMix64) -> (Vec<usize>, Vec<usize>, Vec<usize>) {
    assert!(n >= 4);
    let mut perm: Vec<usize> = (0..n).collect();
    rng.shuffle(&mut perm);

    // Choose non-adjacent J with size in [1, max(1, n/3)] (bias towards >= 2 when n >= 6).
    let max_j = (n / 3).max(1);
    let min_j = if n >= 6 { 2 } else { 1 };
    let target_j = min_j + rng.gen_range_usize(max_j - min_j + 1);

    let mut set_j = Vec::new();
    for &x in &perm {
        if set_j.len() >= target_j {
            break;
        }
        if set_j.iter().all(|&y: &usize| x.abs_diff(y) > 1) {
            set_j.push(x);
        }
    }
    assert!(!set_j.is_empty());

    // Remaining indices available for I and K (leaving room so both are non-empty).
    let mut rem: Vec<usize> = perm.into_iter().filter(|x| !set_j.contains(x)).collect();
    rng.shuffle(&mut rem);
    assert!(rem.len() >= 2);

    let mut set_i = vec![rem[0]];
    let mut set_k = vec![rem[1]];
    for &x in &rem[2..] {
        match rng.gen_range_usize(3) {
            0 => set_i.push(x),
            1 => set_k.push(x),
            _ => {} // leave some indices unused to test proper subsets as well
        }
    }
    set_i.sort_unstable();
    set_j.sort_unstable();
    set_k.sort_unstable();
    assert_sphere_hypothesis(n, &set_i, &set_j, &set_k);
    (set_i, set_j, set_k)
}

/// Check (c): sphere claim on `trials` random valid triples for a given N.
pub fn check_sphere_random_for_n(
    n: usize,
    trials: usize,
    seed: u64,
) -> Result<(usize, usize), String> {
    let ops = SphereOpsRat::new(n);
    let mut rng = SplitMix64::new(seed);
    let mut total_pairs = 0usize;
    for t in 0..trials {
        let (set_i, set_j, set_k) = sample_sphere_triple(n, &mut rng);
        let pairs = verify_sphere_sets(&ops, &set_i, &set_j, &set_k).map_err(|ce| {
            format_counterexample(&format!("sphere-random(trial={t})"), &ce)
        })?;
        total_pairs += pairs;
    }
    Ok((trials, total_pairs))
}

/// Check (d): sphere negative control. J contains two adjacent indices while
/// I, J, K remain pairwise disjoint. Succeeds only when a genuine counterexample is found.
pub fn check_sphere_negative(n: usize) -> Result<Counterexample, String> {
    assert!(n >= 6, "sphere negative control uses N >= 6");
    let ops = SphereOpsRat::new(n);
    // Pairwise disjoint sets with adjacent indices in J:
    // I = [0, 1], J = [2, 3], K = [4, 5].
    let set_i = vec![0, 1];
    let set_j = vec![2, 3];
    let set_k = vec![4, 5];
    match verify_sphere_sets(&ops, &set_i, &set_j, &set_k) {
        Ok(pairs) => Err(format!(
            "sphere negative control FAILED at N={n}: expected mismatch with adjacent J={set_j:?}, but all {pairs} pairs matched"
        )),
        Err(ce) => Ok(ce),
    }
}

/// Core torus B' block checker for arbitrary index sets (I, J, K).
/// A = E_{i, j} (i in I, j in J), C = E_{(j'+1)%N, (k+1)%N} (j' in J, k in K).
/// Expected (I, K) block of B'(A, C) is `c` at (i, k) when j == j', else 0.
pub fn verify_torus_sets(
    ops: &TorusOpsRat,
    set_i: &[usize],
    set_j: &[usize],
    set_k: &[usize],
) -> Result<usize, Counterexample> {
    let n = ops.n;
    let mut c_mats: Vec<(usize, usize, Mat<Rat>, Mat<Rat>)> =
        Vec::with_capacity(set_j.len() * set_k.len());
    for &j2 in set_j {
        for &k in set_k {
            let c = Mat::unit(n, (j2 + 1) % n, (k + 1) % n);
            let lc = ops.lap(&c);
            c_mats.push((j2, k, c, lc));
        }
    }

    let mut pairs = 0usize;
    for &i in set_i {
        for &j in set_j {
            let a = Mat::unit(n, i, j);
            let la = ops.lap(&a);
            for (j2, k, c, lc) in &c_mats {
                let bp = b_prime_with_laps(&a, &la, c, lc);
                for &i2 in set_i {
                    for &k2 in set_k {
                        let want = if j == *j2 && i2 == i && k2 == *k {
                            ops.c
                        } else {
                            Rat::ZERO
                        };
                        let got = bp.get(i2, k2);
                        if got != want {
                            return Err(Counterexample {
                                n,
                                set_i: set_i.to_vec(),
                                set_j: set_j.to_vec(),
                                set_k: set_k.to_vec(),
                                i,
                                j,
                                j2: *j2,
                                k: *k,
                                i2,
                                k2,
                                expected: want,
                                got,
                            });
                        }
                    }
                }
                pairs += 1;
            }
        }
    }
    Ok(pairs)
}

pub fn random_sigma(n: usize, rng: &mut SplitMix64) -> Vec<Rat> {
    (0..n)
        .map(|_| {
            let num = rng.gen_range_i128(-20, 20);
            let den = rng.gen_range_i128(1, 7);
            Rat::new(num, den)
        })
        .collect()
}

/// Check (e): torus claim on residue classes I, J, K = 2, 0, 1 mod 3 for N divisible by 3,
/// with random rational multipliers sigma and both c = +1 and c = -1.
pub fn check_torus_residue(n: usize, seed: u64) -> Result<BlockReport, String> {
    assert!(n % 3 == 0 && n >= 6, "torus residue check requires 3 | N and N >= 6");
    let mut rng = SplitMix64::new(seed);
    let set_i: Vec<usize> = (0..n).filter(|i| i % 3 == 2).collect();
    let set_j: Vec<usize> = (0..n).filter(|i| i % 3 == 0).collect();
    let set_k: Vec<usize> = (0..n).filter(|i| i % 3 == 1).collect();
    assert_torus_hypothesis(n, &set_i, &set_j, &set_k);

    let mut total_pairs = 0usize;
    for &c_val in &[Rat::ONE, Rat::NEG_ONE] {
        let sigma = random_sigma(n, &mut rng);
        let ops = TorusOpsRat::new(sigma, c_val);
        let pairs = verify_torus_sets(&ops, &set_i, &set_j, &set_k)
            .map_err(|ce| format_counterexample(&format!("torus-residue(c={c_val})"), &ce))?;
        total_pairs += pairs;
    }

    Ok(BlockReport {
        n,
        len_i: set_i.len(),
        len_j: set_j.len(),
        len_k: set_k.len(),
        pairs: total_pairs,
    })
}

/// Validate torus hypothesis:
/// 1. J has no two distinct elements within cyclic distance 2.
/// 2. J and K are disjoint.
/// 3. I is disjoint from J + 1 (mod N).
/// 4. I is disjoint from I + 1 (mod N).
pub fn assert_torus_hypothesis(n: usize, set_i: &[usize], set_j: &[usize], set_k: &[usize]) {
    assert!(n >= 3);
    assert!(!set_i.is_empty() && !set_j.is_empty() && !set_k.is_empty());
    for &a in set_j {
        for &b in set_j {
            if a != b {
                assert!(
                    cyclic_dist(a, b, n) > 2,
                    "J has elements {a}, {b} within cyclic distance 2 mod {n}"
                );
            }
        }
    }
    for &j in set_j {
        assert!(!set_k.contains(&j), "J and K overlap at {j}");
        let jp1 = (j + 1) % n;
        assert!(!set_i.contains(&jp1), "I overlaps J+1 at {jp1}");
    }
    for &i in set_i {
        let ip1 = (i + 1) % n;
        assert!(!set_i.contains(&ip1), "I overlaps I+1 at {ip1}");
    }
}

/// Sample a random valid triple (I, J, K) under ONLY the exact torus hypotheses
/// (notably allowing I to overlap J or K when permitted).
pub fn sample_torus_triple(n: usize, rng: &mut SplitMix64) -> (Vec<usize>, Vec<usize>, Vec<usize>) {
    assert!(n >= 6);
    let mut perm: Vec<usize> = (0..n).collect();
    rng.shuffle(&mut perm);

    // 1. Pick J with pairwise cyclic distance > 2 (size 1..=n/3, preferring >= 2).
    let max_j = n / 3;
    let target_j = 2 + rng.gen_range_usize(max_j - 1); // in [2, max_j]
    let mut set_j = Vec::new();
    for &x in &perm {
        if set_j.len() >= target_j {
            break;
        }
        if set_j.iter().all(|&y| cyclic_dist(x, y, n) > 2) {
            set_j.push(x);
        }
    }
    assert!(!set_j.is_empty());

    // 2. Pick K disjoint from J.
    let mut avail_k: Vec<usize> = (0..n).filter(|x| !set_j.contains(x)).collect();
    rng.shuffle(&mut avail_k);
    let max_k = avail_k.len().min((n / 2).max(2));
    let target_k = 1 + rng.gen_range_usize(max_k);
    let mut set_k = avail_k[..target_k].to_vec();

    // 3. Pick I disjoint from J+1 (mod N) and with I disjoint from I+1 (mod N).
    let j_plus_1: Vec<usize> = set_j.iter().map(|&j| (j + 1) % n).collect();
    let mut avail_i: Vec<usize> = (0..n).filter(|x| !j_plus_1.contains(x)).collect();
    rng.shuffle(&mut avail_i);
    let max_i = (n / 2).max(1);
    let target_i = 1 + rng.gen_range_usize(max_i);
    let mut set_i = Vec::new();
    for &x in &avail_i {
        if set_i.len() >= target_i {
            break;
        }
        if set_i.iter().all(|&y| cyclic_dist(x, y, n) > 1) {
            set_i.push(x);
        }
    }
    assert!(!set_i.is_empty());

    set_i.sort_unstable();
    set_j.sort_unstable();
    set_k.sort_unstable();
    assert_torus_hypothesis(n, &set_i, &set_j, &set_k);
    (set_i, set_j, set_k)
}

/// Check (f): torus claim on `trials` random valid triples for a given N,
/// exercising c = +1, c = -1, and random nonzero rational c.
pub fn check_torus_random_for_n(
    n: usize,
    trials: usize,
    seed: u64,
) -> Result<(usize, usize), String> {
    let mut rng = SplitMix64::new(seed);
    let mut total_pairs = 0usize;
    for t in 0..trials {
        let (set_i, set_j, set_k) = sample_torus_triple(n, &mut rng);
        let sigma = random_sigma(n, &mut rng);
        let c_val = match t % 3 {
            0 => Rat::ONE,
            1 => Rat::NEG_ONE,
            _ => {
                let mut num = rng.gen_range_i128(-9, 9);
                if num == 0 {
                    num = 3;
                }
                let den = rng.gen_range_i128(1, 5);
                Rat::new(num, den)
            }
        };
        let ops = TorusOpsRat::new(sigma, c_val);
        let pairs = verify_torus_sets(&ops, &set_i, &set_j, &set_k).map_err(|ce| {
            format_counterexample(&format!("torus-random(trial={t}, c={c_val})"), &ce)
        })?;
        total_pairs += pairs;
    }
    Ok((trials, total_pairs))
}

/// Check (g): torus negative controls for BOTH cyclic distance 1 and cyclic distance 2 in J,
/// while preserving the other three torus hypotheses (J cap K = empty, I cap (J+1) = empty,
/// I cap (I+1) = empty).
pub fn check_torus_negative(n: usize, seed: u64) -> Result<(Counterexample, Counterexample), String> {
    assert!(n >= 6, "torus negative control uses N >= 6");
    let mut rng = SplitMix64::new(seed);
    let mut sigma = random_sigma(n, &mut rng);
    // Ensure sigma has distinct values so distance-1 cancellation cannot hide accidentally.
    if sigma[2 % n] == sigma[4 % n] {
        sigma[2 % n] += Rat::ONE;
    }
    let ops = TorusOpsRat::new(sigma, Rat::ONE);

    // Distance 1 in J: J = [0, 1], J+1 = [1, 2].
    // I = [3, 5] (disjoint from {1, 2}, and I+1 = [4, 0] disjoint from I for N >= 6).
    // K = [2, 3] (disjoint from J = {0, 1}).
    let i_d1 = vec![3, 5];
    let j_d1 = vec![0, 1];
    let k_d1 = vec![2, 3];
    let ce_d1 = match verify_torus_sets(&ops, &i_d1, &j_d1, &k_d1) {
        Ok(pairs) => {
            return Err(format!(
                "torus negative control (dist 1) FAILED at N={n}: all {pairs} pairs matched"
            ));
        }
        Err(ce) => ce,
    };

    // Distance 2 in J (no distance 1 in J): J = [0, 2], J+1 = [1, 3].
    // I = [4] (disjoint from {1, 3}, and I+1 = [5] disjoint from I).
    // K = [1, 3, 5] (disjoint from J = {0, 2}).
    let i_d2 = vec![4];
    let j_d2 = vec![0, 2];
    let k_d2 = vec![1, 3, 5];
    let ce_d2 = match verify_torus_sets(&ops, &i_d2, &j_d2, &k_d2) {
        Ok(pairs) => {
            return Err(format!(
                "torus negative control (dist 2) FAILED at N={n}: all {pairs} pairs matched"
            ));
        }
        Err(ce) => ce,
    };

    Ok((ce_d1, ce_d2))
}

/// Check (h): full pipeline through the inverse Laplacian on the sphere modulo p = 2^61 - 1.
/// Solves Lap(P) = W with trace(P) = 0 by exact elimination over Z/pZ,
/// forms Q(W) = [Lap^{-1} W, W], and verifies
///     (Q(X + Y) - Q(X) - Q(Y))_{i, k} == 2 (m_i - m_k) (x y)_{i, k}  (mod p)
/// for i in I, k in K, where X = Lap(A), Y = Lap(C), A_{i,j} = x_{i,j} / m_j, C_{j,k} = y_{j,k}.
pub fn check_sphere_pipeline_mod(n: usize, seed: u64) -> Result<(usize, usize, usize), String> {
    let ops = SphereOpsMod::new(n);
    let mut rng = SplitMix64::new(seed);

    let set_i: Vec<usize> = (0..n).filter(|i| i % 3 == 0).collect();
    // Exclude m_j == 0 (when N is odd and (N-1)/2 == 1 mod 3), matching verify_embedding.py.
    let set_j: Vec<usize> = (0..n)
        .filter(|&i| i % 3 == 1 && ops.two_m_int[i] != 0)
        .collect();
    let set_k: Vec<usize> = (0..n).filter(|i| i % 3 == 2).collect();

    // Sanity check: none of the nonzero scalings m_j or 2(m_i - m_k) may vanish mod p.
    for &j in &set_j {
        if ops.two_m[j].is_zero() {
            return Err(format!(
                "N={n}: bug: nonzero 2*m_{j} = {} vanished mod p",
                ops.two_m_int[j]
            ));
        }
    }
    for &i in &set_i {
        for &k in &set_k {
            let diff = ops.two_m[i] - ops.two_m[k];
            if diff.is_zero() {
                return Err(format!(
                    "N={n}: bug: 2*(m_{i} - m_{k}) vanished mod p"
                ));
            }
        }
    }

    let mut x_mat = Mat::zeros(n);
    let mut y_mat = Mat::zeros(n);
    let mut a = Mat::zeros(n);
    let mut c = Mat::zeros(n);
    let two = Fp::from_i128(2);

    for &i in &set_i {
        for &j in &set_j {
            let v = Fp::from_i128(rng.gen_range_i128(-9, 9));
            x_mat.set(i, j, v);
            // A_{i,j} = x_{i,j} / m_j = 2 * x_{i,j} / (2 * m_j).
            a.set(i, j, (two * v) / ops.two_m[j]);
        }
    }
    for &j in &set_j {
        for &k in &set_k {
            let v = Fp::from_i128(rng.gen_range_i128(-9, 9));
            y_mat.set(j, k, v);
            c.set(j, k, v);
        }
    }

    let big_x = ops.lap(&a);
    let big_y = ops.lap(&c);
    let big_xy = Mat::lin(&big_x, &big_y, Fp::ONE, Fp::ONE);

    // Solve Lap(P) = W with trace(P) = 0 for W in {X+Y, X, Y}.
    let sols = ops.solve_tracefree_batch(&[big_xy.clone(), big_x.clone(), big_y.clone()])?;
    let q_xy = Mat::comm(&sols[0], &big_xy);
    let q_x = Mat::comm(&sols[1], &big_x);
    let q_y = Mat::comm(&sols[2], &big_y);
    let q_sum = Mat::lin(&q_x, &q_y, Fp::ONE, Fp::ONE);
    let polar = Mat::lin(&q_xy, &q_sum, Fp::ONE, -Fp::ONE);

    for &i in &set_i {
        for &k in &set_k {
            let mut prod = Fp::ZERO;
            for &j in &set_j {
                prod += x_mat.get(i, j) * y_mat.get(j, k);
            }
            // 2 * (m_i - m_k) == 2*m_i - 2*m_k == two_m[i] - two_m[k].
            let want = (ops.two_m[i] - ops.two_m[k]) * prod;
            let got = polar.get(i, k);
            if got != want {
                return Err(format!(
                    "sphere-pipeline-mod mismatch at N={n}, entry ({i}, {k}): expected {want}, got {got}"
                ));
            }
        }
    }

    Ok((set_i.len(), set_j.len(), set_k.len()))
}

/// Check (i): conservation sanity checks on `trials` random rational matrices W (reduced mod p).
/// For each random rational W, take its trace-free part W_tf = W - (trace(W)/N) I,
/// solve Lap(P) = W_tf with trace(P) = 0, and verify:
///   trace(W_tf^{k-1} [P, W_tf]) == 0  for k = 2..=5,
///   trace(P [P, W_tf]) == 0,
/// and likewise with W itself (since [P, W_tf] == [P, W]).
pub fn check_conservation_mod(n: usize, trials: usize, seed: u64) -> Result<usize, String> {
    let ops = SphereOpsMod::new(n);
    let mut rng = SplitMix64::new(seed);
    let inv_n = Fp::from_i128(n as i128).inv();

    let mut w_raw_list = Vec::with_capacity(trials);
    let mut w_tf_list = Vec::with_capacity(trials);
    for _ in 0..trials {
        let mut w_raw = Mat::zeros(n);
        for i in 0..n {
            for j in 0..n {
                let r = Rat::new(rng.gen_range_i128(-15, 15), rng.gen_range_i128(1, 7));
                w_raw.set(i, j, Fp::from_rat(r));
            }
        }
        let mean_tr = w_raw.trace() * inv_n;
        let mut w_tf = w_raw.clone();
        for i in 0..n {
            w_tf.set(i, i, w_tf.get(i, i) - mean_tr);
        }
        w_raw_list.push(w_raw);
        w_tf_list.push(w_tf);
    }

    let p_list = ops.solve_tracefree_batch(&w_tf_list)?;
    for t in 0..trials {
        let p = &p_list[t];
        let w_tf = &w_tf_list[t];
        let w_raw = &w_raw_list[t];

        // Check both W_tf and W_raw.
        for (tag, w) in [("W_tf", w_tf), ("W_raw", w_raw)] {
            let pw = Mat::comm(p, w);
            // Casimir conservation: trace(W^{k-1} [P, W]) == 0 for k = 2..=5.
            let mut w_pow = w.clone(); // W^{k-1}, starts at k=2 -> W^1
            for k in 2..=5usize {
                let tr = Mat::mul(&w_pow, &pw).trace();
                if !tr.is_zero() {
                    return Err(format!(
                        "conservation mismatch at N={n}, trial={t} ({tag}), k={k}: trace(W^{} [P, W]) = {tr} != 0",
                        k - 1
                    ));
                }
                if k < 5 {
                    w_pow = Mat::mul(&w_pow, w);
                }
            }
            // Energy conservation: trace(P [P, W]) == 0.
            let tr_e = Mat::mul(p, &pw).trace();
            if !tr_e.is_zero() {
                return Err(format!(
                    "conservation mismatch at N={n}, trial={t} ({tag}): trace(P [P, W]) = {tr_e} != 0"
                ));
            }
        }
    }
    Ok(trials)
}

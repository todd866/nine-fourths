//! Full exact algebraic verification suite.

use std::process::ExitCode;

use turbulence_ninefourths_sim::axisymmetric::{check_axisymmetric, check_two_block_phase};
use turbulence_ninefourths_sim::cells::check_cells;
use turbulence_ninefourths_sim::chain::check_chain;
use turbulence_ninefourths_sim::checks::{
    check_conservation_mod, check_sphere_negative, check_sphere_pipeline_mod,
    check_sphere_random_for_n, check_sphere_residue, check_sphere_su2, check_torus_negative,
    check_torus_random_for_n, check_torus_residue,
};
use turbulence_ninefourths_sim::clocks::check_clock_theorem;
use turbulence_ninefourths_sim::fp::MODULUS;
use turbulence_ninefourths_sim::half_basis::{
    check_sphere_part_e, check_torus_part_d, SPHERE_PRIME_PRIMARY,
};
use turbulence_ninefourths_sim::half_local::{
    check_exhaustive_negative, check_part_a_recursion, check_torus_interleaved,
};
use turbulence_ninefourths_sim::half_zeitlin::{
    check_char2_odd_ns, check_end_to_end_lifts, check_even_intervals,
    check_factorisation_and_borchardt, check_kernel_formulas, check_odd_exhaustive_minors,
    CHAR2_ODD_NS,
};
use turbulence_ninefourths_sim::liouville::check_liouville;
use turbulence_ninefourths_sim::rings::check_rings;
use turbulence_ninefourths_sim::routing::check_routing;
use turbulence_ninefourths_sim::support::{check_boxes_at_two, check_pairs};
use turbulence_ninefourths_sim::threed::check_threed;
use turbulence_ninefourths_sim::torus_k2::{
    check_nearest_neighbour, check_overlap, check_torus_k2, PRIME,
};
use turbulence_ninefourths_sim::tripod::check_tripod;
use turbulence_ninefourths_sim::whole::check_whole_and_cuts;

fn run_all() -> Result<(), String> {
    // (a) su(2) relations, Lap(I) = 0, eigenvalue l(l+1) on (S+)^l for l = 1..4 (exact over Q).
    println!("=== (a) Sphere su(2) relations and Laplacian spectrum (exact over Q) ===");
    for n in 3..=30usize {
        let nonzero = check_sphere_su2(n)?;
        println!(
            "su2     N={n:2}: [S3,S+]=S+, [S3,S-]=-S-, [S+,S-]=2S3, Lap(I)=0, (S+)^l eig l(l+1) (l=1..4, {nonzero} nonzero)"
        );
    }

    // (b) Sphere claim on residue classes I, J, K = 0, 1, 2 mod 3 for N = 3..=30 (exact over Q).
    println!("=== (b) Sphere residue-class embedding I,J,K = 0,1,2 mod 3 (exact over Q) ===");
    for n in 3..=30usize {
        let r = check_sphere_residue(n)?;
        println!(
            "sphere  N={:2}: <{},{},{}> embedded exactly over Q; {} basis pairs checked",
            r.n, r.len_i, r.len_j, r.len_k, r.pairs
        );
    }

    // (c) Sphere claim on random valid index sets across N = 6..=24 (228 triples >= 200, exact over Q).
    println!("=== (c) Sphere random valid index sets N=6..24 (exact over Q) ===");
    let sphere_rand_trials_per_n = 12usize;
    let mut sphere_rand_total_triples = 0usize;
    let mut sphere_rand_total_pairs = 0usize;
    for n in 6..=24usize {
        let seed = 0x51A0_0000_0000_0000u64 ^ (n as u64);
        let (triples, pairs) = check_sphere_random_for_n(n, sphere_rand_trials_per_n, seed)?;
        sphere_rand_total_triples += triples;
        sphere_rand_total_pairs += pairs;
        println!(
            "sph-rnd N={n:2}: {triples:2} random triples embedded exactly over Q; {pairs} basis pairs checked"
        );
    }
    println!(
        "sph-rnd total: {sphere_rand_total_triples} random triples, {sphere_rand_total_pairs} basis pairs checked"
    );

    // (d) Sphere negative control: adjacent indices in J break the identity (exact over Q).
    println!("=== (d) Sphere negative control: adjacent indices in J (exact over Q) ===");
    for n in 6..=8usize {
        let ce = check_sphere_negative(n)?;
        println!(
            "sph-neg N={:2}: counterexample found (PASS) I={:?} J={:?} K={:?} basis=({},{},{},{}) entry=({},{}) expected={} got={}",
            ce.n, ce.set_i, ce.set_j, ce.set_k, ce.i, ce.j, ce.j2, ce.k, ce.i2, ce.k2, ce.expected, ce.got
        );
    }

    // (e) Torus claim on residue classes I, J, K = 2, 0, 1 mod 3 for N = 6, 9, ..., 30 (exact over Q).
    println!(
        "=== (e) Torus residue-class embedding I,J,K = 2,0,1 mod 3, c=+1,-1 (exact over Q) ==="
    );
    for n in (6..=30usize).step_by(3) {
        let seed = 0x70E0_0000_0000_0000u64 ^ (n as u64);
        let r = check_torus_residue(n, seed)?;
        println!(
            "torus   N={:2}: <{},{},{}> embedded exactly over Q (c=+1 and c=-1); {} basis pairs checked",
            r.n, r.len_i, r.len_j, r.len_k, r.pairs
        );
    }

    // (f) Torus claim on random valid index sets across N = 6..=24 (228 triples >= 200, exact over Q).
    println!("=== (f) Torus random valid index sets N=6..24 (exact over Q) ===");
    let torus_rand_trials_per_n = 12usize;
    let mut torus_rand_total_triples = 0usize;
    let mut torus_rand_total_pairs = 0usize;
    for n in 6..=24usize {
        let seed = 0x70F0_0000_0000_0000u64 ^ (n as u64);
        let (triples, pairs) = check_torus_random_for_n(n, torus_rand_trials_per_n, seed)?;
        torus_rand_total_triples += triples;
        torus_rand_total_pairs += pairs;
        println!(
            "tor-rnd N={n:2}: {triples:2} random triples embedded exactly over Q; {pairs} basis pairs checked"
        );
    }
    println!(
        "tor-rnd total: {torus_rand_total_triples} random triples, {torus_rand_total_pairs} basis pairs checked"
    );

    // (g) Torus negative control: J with cyclic distance 1 or 2 breaks the identity (exact over Q).
    println!("=== (g) Torus negative control: J with cyclic distance 1 or 2 (exact over Q) ===");
    for n in 6..=8usize {
        let seed = 0x7090_0000_0000_0000u64 ^ (n as u64);
        let (ce1, ce2) = check_torus_negative(n, seed)?;
        println!(
            "tor-ng1 N={:2}: dist-1 counterexample found (PASS) I={:?} J={:?} K={:?} basis=({},{},{},{}) entry=({},{}) expected={} got={}",
            ce1.n, ce1.set_i, ce1.set_j, ce1.set_k, ce1.i, ce1.j, ce1.j2, ce1.k, ce1.i2, ce1.k2, ce1.expected, ce1.got
        );
        println!(
            "tor-ng2 N={:2}: dist-2 counterexample found (PASS) I={:?} J={:?} K={:?} basis=({},{},{},{}) entry=({},{}) expected={} got={}",
            ce2.n, ce2.set_i, ce2.set_j, ce2.set_k, ce2.i, ce2.j, ce2.j2, ce2.k, ce2.i2, ce2.k2, ce2.expected, ce2.got
        );
    }

    // (h) Full sphere pipeline through Lap^-1 in Z/pZ with p = 2^61 - 1.
    println!(
        "=== (h) Sphere full pipeline through Lap^-1 (check modulo p = 2^61 - 1 = {MODULUS}) ==="
    );
    for n in 6..=16usize {
        let seed = 0x8100_0000_0000_0000u64 ^ (n as u64);
        let (a, b, c) = check_sphere_pipeline_mod(n, seed)?;
        println!(
            "pipe-p  N={n:2}: full pipeline through Lap^-1 returns <{a},{b},{c}> product (mod p = 2^61 - 1)"
        );
    }

    // (i) Conservation sanity checks on random rational W reduced mod p = 2^61 - 1.
    println!(
        "=== (i) Conservation sanity checks trace(W^(k-1)[P,W])=0 (k=2..5), trace(P[P,W])=0 (mod p = 2^61 - 1) ==="
    );
    for n in 4..=8usize {
        let seed = 0x9100_0000_0000_0000u64 ^ (n as u64);
        let trials = check_conservation_mod(n, 5, seed)?;
        println!(
            "cons-p  N={n:2}: {trials} random rational W verified (Casimirs k=2..5 and energy = 0 mod p)"
        );
    }

    println!("=== (j) Axisymmetric matrix field (exact over Q) ===");
    let (skew, overlap) = check_axisymmetric()?;
    println!("axisym  N=4..8: both polar components equal -[P,B]; the (I,I) swirl block is -AC; B=0 gives the 2D field");
    println!("axisym  N=3m, m=2..6: skew P and B give AC in commutator block (1,3) and -AC in the swirl field");
    for (label, witness) in [("two skew blocks", skew), ("overlapping indices", overlap)] {
        println!(
            "axisym  {label} counterexample (PASS): entry={:?} expected={} got={}",
            witness.entry, witness.expected, witness.got
        );
    }

    println!("=== (k) Tripod optimality certificates and attainment (exact over Q) ===");
    let tripod = check_tripod()?;
    println!(
        "tripod  {} positive arm triples: price, reciprocal arm recovery and exact attainment",
        tripod.arm_triples
    );
    println!(
        "tripod  both polynomial certificates verified for {} sorted exponent triples x {} positive arm triples",
        tripod.active_triples + tripod.flat_triples,
        tripod.arm_triples,
    );
    println!(
        "tripod  {} active triples: bound F with equality on a*U=b*V=c*W; reciprocal arms attain F and normalised arms have price 1",
        tripod.active_triples
    );
    println!(
        "tripod  {} flat triples including threshold: positive tripods stay strictly below x+y",
        tripod.flat_triples
    );
    println!("tripod  rectangular exponent equals the symmetric square and volume plus penalty on the exponent grid");
    for (z, [p, q, r]) in tripod.wire_rates {
        println!("tripod  box (1,1,{z}): optimal wire rates ({p},{q},{r})");
    }
    for (t, value) in tripod.flat_ratios {
        println!("tripod  flat box (1,1,1/3), arms (1,{t},1): ratio {value} increases toward 2");
    }
    println!(
        "tripod  zero arms: price a+b+c gives ratio <= x+y, with equality only on (0,b,0) when z<y"
    );
    let (unclipped, flat) = tripod.unclipped_witness;
    println!("tripod  unclipped-exponent counterexample (PASS): box (1,1,1/4), F={unclipped}, true supremum={flat}, excess={}", unclipped - flat);
    let (volume, attained) = tripod.volume_law_witness;
    let (correct, wrong) = tripod.wrong_arm_witness;
    println!("tripod  volume-law counterexample (PASS): arms=(1,1,2), volume={volume}, attained={attained}");
    println!("tripod  wrong-arm counterexample (PASS): arms=(1,1,2), reciprocal a={correct}, all-plus formula={wrong}");

    println!("=== (l) Liouville and friction Jacobian traces (exact over Q) ===");
    let liouville = check_liouville()?;
    println!("liouv   div Q=0 on sphere N=3,4,5 and torus N=3,4,6; div F=0 on sphere N=3,4,5 (4 rational trials per size)");
    for (i, n) in (3..=5).enumerate() {
        println!(
            "liouv   N={n}: tr(Lap)={}, div(-nu Lap W)={} at nu=2/3",
            liouville.lap_trace[i], liouville.friction_divergence[i]
        );
    }
    println!(
        "liouv   cubic counterexample (PASS): div(tr(W^2) W)={} at W=diag(1,0,-1)",
        liouville.cubic_divergence
    );

    println!("=== (m) Cell collisions and separations on (Z/12)^2 ===");
    println!("cells   shear (a+b,b) and second map (2a+b,a+b) are bijective modulo 12");
    for report in check_cells()? {
        let g = report.g;
        // g is the number of cells per side, so each cell is a w x w block of lattice points.
        let w = 12 / g;
        for (label, counts) in [
            ("shear", report.shear),
            ("second bijection", report.second_bijection),
        ] {
            println!(
                "cells   {g}x{g} grid of {w}x{w}-point cells, {label}: collisions={}, separations={}, net={}; doubly stochastic after normalising by cell size",
                counts.collisions, counts.separations, counts.net()
            );
        }
        let counts = report.contraction;
        println!(
            "cells   {g}x{g} grid of {w}x{w}-point cells, contraction (a-a%2,b): collisions={}, separations={}, net={}",
            counts.collisions,
            counts.separations,
            counts.net()
        );
    }
    println!("cells   all net counts equal (sum_d m_d^2 - k*s^2)/2");
    println!("cells   the contraction merges points 2j and 2j+1: cells of even width never see it (net 0), cells of width 3 do (net 72)");

    println!("=== (n) Ring tensor flattening ranks (exact elimination over Q) ===");
    for report in check_rings()? {
        let cut = if report.parties == 3 {
            "best single-party"
        } else {
            "even | odd"
        };
        println!(
            "ring    k={}, n={}: {cut} flattening rank {}",
            report.parties, report.wire_size, report.flattening_rank
        );
    }
    println!("ring    k=2 and k=4: tensor rank is exactly n^k, with one term per wire-index assignment for the upper bound");
    println!("ring    k=3: the best flattening lower bound is n^2");

    println!("=== (o) Zeitlin torus Laplacian (exact over F_{PRIME}) ===");
    for report in check_torus_k2()? {
        let [consecutive, residues, random] = report.ranks;
        println!(
            "k2      N={:2}, m={}: ranks {consecutive}/{residues}/{random}; consecutive max m={}; {} basis lifts by each method; {} polar pairs",
            report.n, report.m, report.consecutive_max, report.lifted_units, report.polar_pairs
        );
    }
    println!("k2      ranks listed for consecutive/residue/random blocks; rank and interpolation lifts passed on every basis element");
    println!("k2      Fourier and kernel Laplacians and trace-free inverses agree; one quadratic evaluation gave XY in all 66 random trials");
    let overlap = check_overlap()?;
    println!(
        "k2      overlap (N=6, I=[0,1], J=[1,2]): X=E{:?}, Y=E{:?}, block entry {:?} expected {}, got {}",
        overlap.x, overlap.y, overlap.entry, overlap.expected, overlap.got
    );
    println!(
        "k2      N=4, b=0, distance 2: Zeitlin kernel {}, nearest-neighbour kernel 0",
        check_nearest_neighbour()?
    );

    println!("=== (p) Nonnegative matrix multiplication tensor support ===");
    let (boxes, legal_boxes) = check_boxes_at_two()?;
    println!("support n=2: {boxes} nonempty boxes checked, {legal_boxes} legal, all singletons");
    for n in 2..=6 {
        println!(
            "support n={n}: {} distinct legal pairs checked, each spanning an illegal triple",
            check_pairs(n)?
        );
    }
    println!("support nonnegative rank-one terms cannot cancel; a legal box is a singleton, so at least n^3 terms are required");

    println!("=== (q) One additive address per matrix entry ===");
    for n in 2..=4 {
        let report = check_routing(n)?;
        println!(
            "routing n={n}: {} sharp sextuples; {}/{} undersized assignments gave a verified spurious triad; {}/{} legal assignments recovered",
            report.sharp_sextuples, report.undersized_trials, report.undersized_trials,
            report.recovery_trials, report.recovery_trials
        );
    }
    println!("routing legal triangles force differences; routing forces alpha_i+beta_j+gamma_k to be distinct, so |G| >= n^3");

    println!("=== (r) Two-block axisymmetric phase witness (exact over Q) ===");
    for m in 2..=6 {
        check_two_block_phase(m)?;
    }
    println!("phase   m=2..6: P real skew, B skew-Hermitian; Re Z=AC-(AC)^T, Im Z=AC+(AC)^T; (Re Z+Im Z)/2=AC");

    println!("=== (s) Proposition 13(a): side floor((N-1)/2) for the two local Laplacians (exact over Q) ===");
    let part_a_reports = check_part_a_recursion(3, 16, 3)?;
    let part_a_units: usize = part_a_reports.iter().map(|r| r.units_checked).sum();
    let part_a_evals: usize = part_a_reports.iter().map(|r| r.eval_trials).sum();
    for r in &part_a_reports {
        println!(
            "local   N={:2}, m={}: sphere & torus recursion lifts verified on {} basis units; {} random XY evaluations",
            r.n, r.m, r.units_checked, r.eval_trials
        );
    }
    println!(
        "local   total N=3..16: {} basis units and {} random one-evaluation products verified per operator",
        part_a_units, part_a_evals
    );
    for r in check_torus_interleaved(&[6, 10, 14], 3)? {
        println!(
            "local   torus interleaved N={:2}, m={}: exact lift verified on {} basis units; {} random XY evaluations",
            r.n, r.m, r.units_checked, r.eval_trials
        );
    }
    for r in check_exhaustive_negative()? {
        println!(
            "local   exhaustive {} N={:2}, m={}: {} complementary pairs checked over Q, max rank {} < {} (no lift)",
            r.operator, r.n, r.m, r.pairs_checked, r.max_rank, r.target_dim
        );
    }

    println!("=== (t) Proposition 13(b)-(c): Zeitlin torus symbol at side floor(N/2) ===");
    let kf = check_kernel_formulas(3, 40)?;
    println!(
        "half-z  kernel formulas N={}..{}: {} sizes, {} nonzero-offset entries matched definition (b^2 drops)",
        kf.n_min, kf.n_max, kf.ns_checked, kf.entries_checked
    );
    let ir = check_even_intervals(40)?;
    println!(
        "half-z  even intervals N<=40 (all m<=N/2, all b): {} diagonals ({} nonempty), {} (i,j) pairs with 0 < i-j < N",
        ir.total_diagonals, ir.nonempty_diagonals, ir.pairs_checked
    );
    let fr = check_factorisation_and_borchardt(20)?;
    println!(
        "half-z  factorisation even N<=20, m=N/2 (mod p={}): {} identities matched (Ryser perm); {} nonsingular, {} inconclusive; Borchardt sizes 1..6: {} random trials matched",
        fr.prime, fr.identities_checked, fr.nonsingular_mod_p, fr.inconclusive_mod_p, fr.borchardt_trials
    );
    for c2 in check_char2_odd_ns(&CHAR2_ODD_NS, 200)? {
        println!(
            "half-z  GF(2^{:2}) odd N={:2} (mod 0x{:x}): {} distinct points, kernel matches Cauchy form, {} random minors nonsingular",
            c2.k, c2.n, c2.modulus, c2.n, c2.random_minors_checked
        );
    }
    for ex in check_odd_exhaustive_minors()? {
        println!(
            "half-z  odd exhaustive N={:2} (mod p={}): {} disjoint equal-size pairs, {} nonsingular, {} inconclusive",
            ex.n, ex.prime, ex.total_pairs, ex.nonsingular_mod_p, ex.inconclusive_mod_p
        );
    }
    let e2e = check_end_to_end_lifts(3, 24, 2)?;
    let mut e2e_units = 0usize;
    let mut e2e_evals = 0usize;
    let mut e2e_sets = 0usize;
    for r in &e2e.rows {
        e2e_units += r.units_verified;
        e2e_evals += r.eval_trials_verified;
        e2e_sets += r.sets_verified;
        println!(
            "half-z  lift N={:2}, m={:2} (mod p={}): {} set(s) verified ({} inconclusive), {} basis units, {} random XY evaluations",
            r.n, r.m, e2e.prime, r.sets_verified, r.sets_inconclusive, r.units_verified, r.eval_trials_verified
        );
    }
    println!(
        "half-z  end-to-end total N=3..24: {} sets verified, {} inconclusive, {} basis units, {} random XY evaluations",
        e2e_sets, e2e.total_inconclusive, e2e_units, e2e_evals
    );

    println!("=== (u) Proposition 13(d)-(e): basis-change lifts at side N/2 for even N ===");
    let half_basis_max_n = 50usize;
    let torus_d = check_torus_part_d(4, half_basis_max_n, 2)?;
    let mut torus_d_diags = 0usize;
    let mut torus_d_evals = 0usize;
    let mut torus_d_retries = 0usize;
    for r in &torus_d {
        torus_d_diags += r.odd_diagonals_checked;
        torus_d_evals += r.eval_trials;
        torus_d_retries += r.retries.len();
        if r.n % 4 == 0 {
            println!(
                "half-b  torus(d)  N={:2}, m={:2} (mod p={}): f_k basis rank {}/{}, {} odd diags det=2*c+^m; {} random XY evaluations",
                r.n, r.m, r.prime, r.basis_l_rank, r.m * r.m, r.odd_diagonals_checked, r.eval_trials
            );
        } else {
            let std_rank = r.std_l_rank.unwrap_or(0);
            println!(
                "half-b  torus(d)  N={:2}, m={:2} (mod p={}): f_k basis rank {}/{} (expected (m-1)^2={}), std basis rank {}/{}; {} odd diags det=0; {} random XY evaluations",
                r.n,
                r.m,
                r.prime,
                r.basis_l_rank,
                r.m * r.m,
                r.expected_basis_l_rank,
                std_rank,
                r.m * r.m,
                r.odd_diagonals_checked,
                r.eval_trials
            );
        }
        for retry in &r.retries {
            println!(
                "half-b  prime-retry {}: p1={} rank {} -> p2={} rank {} (expected {})",
                retry.context,
                retry.primary_prime,
                retry.primary_rank,
                retry.secondary_prime,
                retry.secondary_rank,
                retry.expected_rank
            );
        }
    }
    println!(
        "half-b  torus(d)  total even N=4..{}: {} sizes, {} odd diagonals verified, {} random XY evaluations, {} prime retries",
        half_basis_max_n,
        torus_d.len(),
        torus_d_diags,
        torus_d_evals,
        torus_d_retries
    );

    let sphere_e = check_sphere_part_e(4, half_basis_max_n, 2)?;
    let mut sphere_e_pairs = 0usize;
    let mut sphere_e_eps = 0usize;
    let mut sphere_e_evals = 0usize;
    let mut sphere_e_retries = 0usize;
    for r in &sphere_e {
        sphere_e_pairs += r.first_order_pairs;
        sphere_e_eps += r.eps_full_rank;
        sphere_e_evals += r.eval_trials;
        sphere_e_retries += r.retries.len();
        println!(
            "half-b  sphere(e) N={:2}, m={:2} (mod p={}): su(2)+v(t)+L_0 diag kernel; {} first-order pairs; {}/{} eps full rank {}; {} random XY evaluations (eps={})",
            r.n,
            r.m,
            r.prime,
            r.first_order_pairs,
            r.eps_full_rank,
            r.eps_checked,
            r.m * r.m,
            r.eval_trials,
            r.eval_eps_label
        );
        for retry in &r.retries {
            println!(
                "half-b  prime-retry {}: p1={} rank {} -> p2={} rank {} (expected {})",
                retry.context,
                retry.primary_prime,
                retry.primary_rank,
                retry.secondary_prime,
                retry.secondary_rank,
                retry.expected_rank
            );
        }
    }
    println!(
        "half-b  sphere(e) total even N=4..{} (mod p=2^61-1={}): {} sizes, {} first-order pairs, {} full-rank eps checks, {} random XY evaluations, {} prime retries",
        half_basis_max_n,
        SPHERE_PRIME_PRIMARY,
        sphere_e.len(),
        sphere_e_pairs,
        sphere_e_eps,
        sphere_e_evals,
        sphere_e_retries
    );

    println!("=== (v) Whole versus its cuts: tripod, rectangular law, T_n vs D_{{n^2}}, block commutator, Pass T torus ===");
    let whole = check_whole_and_cuts()?;
    println!(
        "whole   A: {} positive rational arm triples verified (AM-HM >= 8/9, eq iff equal; D(3/8)=1, D(1)=8/3, 6/(8/3)=9/4)",
        whole.tripod_triples
    );
    println!(
        "whole   B: {} sorted triples ({} active, {} flat) verified (threshold, reciprocal form, >= (3/4)(x+y+z) eq iff cube)",
        whole.rect_triples, whole.rect_active, whole.rect_flat
    );
    println!(
        "whole   C: T_2/D_4 cuts {:?}/{:?} and T_3/D_9 cuts {:?}/{:?} (exact over Q and Fp); D has rank-1 slices, T_n has slice rank >= n",
        whole.cut_ranks_n2.0, whole.cut_ranks_n2.1, whole.cut_ranks_n3.0, whole.cut_ranks_n3.1
    );
    println!(
        "whole   D: {} random integer block trials (sizes m=1..6): [U12(A),U23(B)]_(1,3) = AB, reversed = -AB, combo isolates both coeffs",
        whole.comm_trials
    );
    println!(
        "whole   E: Pass T 3-torus exact in Q(i,sqrt(3)): m=1 support {:?} ({} modes), m=3 ({} grids) support {:?} ({} modes), curl & Leray residual = 0",
        whole.torus_m1_support, whole.torus_m1_modes, whole.torus_m3_trials, whole.torus_m3_support, whole.torus_m3_modes
    );

    println!("=== (w) Clock theorem: gauge criterion, 16 orbits, block restriction, counterexamples, loop D, slot arithmetic ===");
    let clocks = check_clock_theorem()?;
    for &(n, total, offdiag, orbs) in &clocks.counts {
        println!(
            "clocks  A/B n={n}: {total} balanced monomials ({offdiag} off-diag triangles); {} orbits {:?}",
            orbs[0] + orbs[1] + orbs[2],
            orbs
        );
    }
    println!(
        "clocks  C: {} disjoint-block trials (n=3..9, contiguous & interleaved): Delta_+ = tr(ABC), Delta_- = 0, all 14 loop/2-cycle orbits = 0",
        clocks.block_trials
    );
    println!(
        "clocks  D: CE1 ({} (M,q) configs) invariant under (Z/q)^M x S_M and equal to D_{{Mq}}; CE2 ({} trials, n=3..6) rank-1 tr(XYZ) factorises",
        clocks.ce1_configs, clocks.ce2_trials
    );
    println!(
        "clocks  E: {} entries checked for 4D = (n-2) s^3 - sum_i (s-2e_i)^3 (n=3..6); cut ranks {:?}",
        clocks.loop_d_entries, clocks.loop_d_cut_ranks
    );
    println!("clocks  F: rational-exponent slot arithmetic (9/4)*{{1, 1/2, 3/2}} = {{9/4, 9/8, 27/8}}, excess 9/4 - 2 = 1/4");

    println!("=== (x) Full argument chain S1–S6: cuts, Strassen/naive records, flat clocks, viscosity scaling ===");
    let chain = check_chain()?;
    println!(
        "chain   S1-S2: T_2/D_4 cuts {:?}/{:?}; S3: Strassen-7 & naive-8 on {} basis + {} random pairs, {} recursion depths",
        chain.s1_s2_cut_ranks_t2, chain.s1_s2_cut_ranks_d4, chain.s3_basis_pairs, chain.s3_random_pairs, chain.s3_recursion_depths
    );
    println!(
        "chain   S4: {} rational arrays (n=3..6), {} factorisation triples; non-flat n=3 prod={}, sum={} vs flat {}",
        chain.s4_arrays_checked, chain.s4_factorisation_triples, chain.s4_nonflat_triangle_product, chain.s4_nonflat_actual_sum, chain.s4_nonflat_factorised_sum
    );
    println!(
        "chain   S5-S6: {} h>-1 points (contact=1 iff h=1/3); conditional whole={}, cut={}, excess={}",
        chain.s5_h_grid_checked, chain.s6_whole_exp, chain.s6_cut_exp, chain.s6_excess_exp
    );

    println!("=== (y) Three-dimensional cases: 2.5D block commutator, real-form recovery, 4-product upper bound, 3D exponents ===");
    let threed = check_threed()?;
    println!(
        "threed  1-3 (N=2..8): {} disjoint-block [P,Z]|_II=AB cases; {} real-form Re C+Im C=2AB cases; {} four-product 2.5D/Hopf cases",
        threed.block_cases, threed.real_form_cases, threed.upper_cases
    );
    println!(
        "threed  4 (exact Q, {} omega pts): cells={}, equal-time cut={} (excess 0); group-conv 3(9/4+1)/4={} (overshoots by {}, FAILS)",
        threed.omega_grid_checked, threed.cells_exp, threed.cut_exp, threed.group_conv_exp, threed.group_conv_overshoot
    );

    println!("ALL CHECKS PASSED");
    Ok(())
}

fn main() -> ExitCode {
    match run_all() {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("CHECK FAILED: {msg}");
            ExitCode::FAILURE
        }
    }
}

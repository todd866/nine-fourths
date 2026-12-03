//! Exact checks for the Modin–Preston axisymmetric matrix field.

use crate::mat::Mat;
use crate::operators::{solve_tracefree_batch, SphereOpsRat};
use crate::rat::Rat;
use crate::rng::SplitMix64;

#[derive(Debug)]
pub struct BlockWitness {
    pub entry: (usize, usize),
    pub expected: Rat,
    pub got: Rat,
}

fn random_block(n: usize, rng: &mut SplitMix64) -> Mat<Rat> {
    let mut block = Mat::zeros(n);
    for i in 0..n {
        for j in 0..n {
            block.set(i, j, Rat::from_int(rng.gen_range_i128(-9, 9)));
        }
    }
    block
}

fn put_block(dst: &mut Mat<Rat>, block: &Mat<Rat>, row: usize, col: usize, skew: bool) {
    for i in 0..block.dim() {
        for j in 0..block.dim() {
            let value = block.get(i, j);
            dst.set(row + i, col + j, value);
            if skew {
                dst.set(col + j, row + i, -value);
            }
        }
    }
}

fn read_block(src: &Mat<Rat>, size: usize, row: usize, col: usize) -> Mat<Rat> {
    let mut block = Mat::zeros(size);
    for i in 0..size {
        for j in 0..size {
            block.set(i, j, src.get(row + i, col + j));
        }
    }
    block
}

fn skew(m: &Mat<Rat>) -> bool {
    (0..m.dim()).all(|i| (0..m.dim()).all(|j| m.get(i, j) == -m.get(j, i)))
}

/// Equation (25), with W = Lap(P) and the common 1/hbar factor suppressed.
fn field(p: &Mat<Rat>, w: &Mat<Rat>, b: &Mat<Rat>) -> (Mat<Rat>, Mat<Rat>) {
    let wb = Mat::lin(w, b, Rat::ONE, Rat::ONE);
    (
        Mat::comm(p, &wb).scale(Rat::NEG_ONE),
        Mat::comm(p, b).scale(Rat::NEG_ONE),
    )
}

/// The polar form has -[P,B] in both slots, and B = 0 gives the 2D field.
fn check_polar(ops: &SphereOpsRat, p: &Mat<Rat>, b: &Mat<Rat>) -> Result<Mat<Rat>, String> {
    let n = ops.n;
    let w = ops.lap(p);
    let zero = Mat::zeros(n);
    // The W inputs to F(W,B), F(W,0), F(0,B) are W, W, 0.
    let inverses = solve_tracefree_batch(n, |x| ops.lap(x), &[w.clone(), zero.clone()])?;
    let sum = field(&inverses[0], &w, b);
    let left = field(&inverses[0], &w, &zero);
    let right = field(&inverses[1], &zero, b);
    let difference = |sum, left, right| {
        let pure = Mat::lin(left, right, Rat::ONE, Rat::ONE);
        Mat::lin(sum, &pure, Rat::ONE, Rat::NEG_ONE)
    };
    let expected = Mat::comm(p, b).scale(Rat::NEG_ONE);
    let swirl = difference(&sum.1, &left.1, &right.1);
    if difference(&sum.0, &left.0, &right.0) != expected || swirl != expected {
        return Err(format!("N={n}: both polar components should be -[P,B]"));
    }
    if left.0 != Mat::comm(p, &w).scale(Rat::NEG_ONE) || !left.1.is_zero() {
        return Err(format!("N={n}: B=0 did not reduce to the 2D field"));
    }
    Ok(swirl)
}

fn counterexample(
    label: &str,
    expected: &Mat<Rat>,
    got: &Mat<Rat>,
) -> Result<BlockWitness, String> {
    for i in 0..expected.dim() {
        for j in 0..expected.dim() {
            if expected.get(i, j) != got.get(i, j) {
                return Ok(BlockWitness {
                    entry: (i, j),
                    expected: expected.get(i, j),
                    got: got.get(i, j),
                });
            }
        }
    }
    Err(format!(
        "{label}: expected a counterexample to product isolation"
    ))
}

/// Disjoint two-block inputs recover a product in the polar swirl block.
/// Three skew blocks recover a product in the swirl field itself.
pub fn check_axisymmetric() -> Result<(BlockWitness, BlockWitness), String> {
    let mut rng = SplitMix64::new(0xA715_5EED);
    for n in 4..=8 {
        let ops = SphereOpsRat::new(n);
        let h = n / 2;
        let a = random_block(h, &mut rng);
        let c = random_block(h, &mut rng);
        let mut p = Mat::zeros(n);
        let mut b = Mat::zeros(n);
        put_block(&mut p, &a, 0, h, false);
        put_block(&mut b, &c, h, 0, false);
        let swirl = check_polar(&ops, &p, &b)?;
        if read_block(&swirl, h, 0, 0) != Mat::mul(&a, &c).scale(Rat::NEG_ONE) {
            return Err(format!("N={n}: polar (I,I) block did not equal -AC"));
        }
    }

    for m in 2..=6 {
        let n = 3 * m;
        let ops = SphereOpsRat::new(n);
        let a = random_block(m, &mut rng);
        let c = random_block(m, &mut rng);
        let mut p = Mat::zeros(n);
        let mut b = Mat::zeros(n);
        put_block(&mut p, &a, 0, m, true);
        put_block(&mut b, &c, m, 2 * m, true);
        let product = Mat::mul(&a, &c);
        if !skew(&p) || !skew(&b) || read_block(&Mat::comm(&p, &b), m, 0, 2 * m) != product {
            return Err(format!(
                "N={n}: skew three-block commutator did not isolate AC"
            ));
        }
        let w = ops.lap(&p);
        let inverse = solve_tracefree_batch(n, |x| ops.lap(x), std::slice::from_ref(&w))?;
        let (_, swirl) = field(&inverse[0], &w, &b);
        if read_block(&swirl, m, 0, 2 * m) != product.scale(Rat::NEG_ONE) {
            return Err(format!("N={n}: three-block swirl field did not return -AC"));
        }
    }

    // Two skew blocks mix AC with its transpose in the top-left commutator block.
    let a = Mat::unit(2, 0, 0);
    let c = Mat::unit(2, 0, 1);
    let mut p = Mat::zeros(4);
    let mut b = Mat::zeros(4);
    put_block(&mut p, &a, 0, 2, true);
    put_block(&mut b, &c, 2, 0, true);
    let product = Mat::mul(&a, &c);
    let mixed = read_block(&Mat::comm(&p, &b), 2, 0, 0);
    for i in 0..2 {
        for j in 0..2 {
            if mixed.get(i, j) != product.get(i, j) - product.get(j, i) {
                return Err("skew two-block control: expected AC - (AC)^T".into());
            }
        }
    }
    let skew_witness = counterexample("skew two-block control", &product, &mixed)?;

    // With I=[0,1], J=[1,2], the reverse product contributes at entry (1,1) in I.
    let p = Mat::unit(3, 0, 1);
    let b = Mat::unit(3, 1, 0);
    let swirl = check_polar(&SphereOpsRat::new(3), &p, &b)?;
    let expected = Mat::mul(&p, &b).scale(Rat::NEG_ONE);
    let overlap_witness = counterexample(
        "overlapping-index control",
        &read_block(&expected, 2, 0, 0),
        &read_block(&swirl, 2, 0, 0),
    )?;
    Ok((skew_witness, overlap_witness))
}

/// Decode the product from a two-block commutator with phase 1 + i.
pub fn check_two_block_phase(m: usize) -> Result<(), String> {
    let mut rng = SplitMix64::new(0x2_b10c + m as u64);
    let a = random_block(m, &mut rng).scale(Rat::new(1, 3));
    let c = random_block(m, &mut rng).scale(Rat::new(1, 5));
    let mut p = Mat::zeros(2 * m);
    let mut b_re = Mat::zeros(2 * m);
    let mut b_im = Mat::zeros(2 * m);
    put_block(&mut p, &a, 0, m, true);
    put_block(&mut b_re, &c, m, 0, true);
    put_block(&mut b_im, &c, m, 0, false);
    for i in 0..m {
        for j in 0..m {
            b_im.set(j, m + i, c.get(i, j));
        }
    }
    let symmetric = (0..2 * m).all(|i| (0..2 * m).all(|j| b_im.get(i, j) == b_im.get(j, i)));
    if !skew(&p) || !skew(&b_re) || !symmetric {
        return Err(format!("m={m}: expected real skew P and skew-Hermitian B"));
    }

    let re = read_block(&Mat::comm(&p, &b_re), m, 0, 0);
    let im = read_block(&Mat::comm(&p, &b_im), m, 0, 0);
    let product = Mat::mul(&a, &c);
    for i in 0..m {
        for j in 0..m {
            let direct = product.get(i, j);
            let transposed = product.get(j, i);
            if re.get(i, j) != direct - transposed || im.get(i, j) != direct + transposed {
                return Err(format!("m={m}: wrong commutator parts at ({i},{j})"));
            }
        }
    }
    let half = Rat::new(1, 2);
    if Mat::lin(&re, &im, half, half) != product {
        return Err(format!("m={m}: phase decoding did not return AC"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    #[test]
    fn exact_axisymmetric_field_and_controls() {
        let (skew, overlap) = super::check_axisymmetric().expect("axisymmetric check failed");
        assert_ne!(skew.expected, skew.got);
        assert_ne!(overlap.expected, overlap.got);
    }

    #[test]
    fn exact_two_block_phase() {
        for m in 2..=6 {
            super::check_two_block_phase(m).unwrap();
        }
    }
}

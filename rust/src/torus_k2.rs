//! Exact lifts for Zeitlin's original torus symbol a² + b².

use crate::fp::PrimeField;
use crate::mat::Mat;
use crate::operators::{row_reduce, TorusOpsRat};
use crate::rat::Rat;
use crate::rng::SplitMix64;

// The first prime congruent to 1 modulo lcm(3, ..., 24).
pub const PRIME: u64 = 10_708_457_761;
type F = PrimeField<PRIME>;
type Matrix = Mat<F>;

fn centered(k: usize, n: usize) -> i64 {
    if k < n.div_ceil(2) {
        k as i64
    } else {
        k as i64 - n as i64
    }
}

#[derive(Copy, Clone)]
enum Direction {
    Lap,
    Inverse,
}

struct Torus {
    n: usize,
    powers: Vec<F>,
    inv_n: F,
    lap_symbols: Vec<Vec<F>>,
    inv_symbols: Vec<Vec<F>>,
    lap_kernel: Vec<Vec<F>>,
    inv_kernel: Vec<Vec<F>>,
}

impl Torus {
    fn new(n: usize) -> Self {
        assert!((PRIME - 1) % n as u64 == 0 && PRIME > (n * n) as u64);
        let root = (2..PRIME)
            .map(|base| F::new(base).pow((PRIME - 1) / n as u64))
            .find(|&g| g.pow(n as u64) == F::ONE && (1..n).all(|k| g.pow(k as u64) != F::ONE))
            .expect("primitive root of order N");
        let powers: Vec<_> = (0..n).map(|i| root.pow(i as u64)).collect();
        let inv_n = F::new(n as u64).inv();
        let lap_symbols: Vec<Vec<_>> = (0..n)
            .map(|b| {
                (0..n)
                    .map(|a| F::new((centered(a, n).pow(2) + centered(b, n).pow(2)) as u64))
                    .collect()
            })
            .collect();
        let mut inv_symbols = lap_symbols.clone();
        for (b, symbols) in inv_symbols.iter_mut().enumerate() {
            for (a, symbol) in symbols.iter_mut().enumerate() {
                if (a, b) != (0, 0) {
                    *symbol = symbol.inv();
                }
            }
        }
        let kernel = |symbols: &[Vec<F>]| {
            symbols
                .iter()
                .map(|diagonal| {
                    (0..n)
                        .map(|d| {
                            (0..n).fold(F::ZERO, |sum, a| sum + diagonal[a] * powers[a * d % n])
                                * inv_n
                        })
                        .collect()
                })
                .collect()
        };
        let lap_kernel = kernel(&lap_symbols);
        let inv_kernel = kernel(&inv_symbols);
        Self {
            n,
            powers,
            inv_n,
            lap_symbols,
            inv_symbols,
            lap_kernel,
            inv_kernel,
        }
    }

    fn offset(&self, row: usize, col: usize) -> usize {
        (row + self.n - col) % self.n
    }

    fn map_diagonals(
        &self,
        input: &Matrix,
        direction: Direction,
        mut map: impl FnMut(usize, &[F]) -> Vec<F>,
    ) -> Matrix {
        assert_eq!(input.dim(), self.n);
        if let Direction::Inverse = direction {
            assert!(
                input.trace().is_zero(),
                "Lap inverse requires trace-free input"
            );
        }
        let mut result = Matrix::zeros(self.n);
        for b in 0..self.n {
            let diagonal: Vec<_> = (0..self.n)
                .map(|i| input.get(i, self.offset(i, b)))
                .collect();
            for (i, value) in map(b, &diagonal).into_iter().enumerate() {
                result.set(i, self.offset(i, b), value);
            }
        }
        result
    }

    fn fourier(&self, input: &Matrix, direction: Direction) -> Matrix {
        let symbols = match direction {
            Direction::Lap => &self.lap_symbols,
            Direction::Inverse => &self.inv_symbols,
        };
        self.map_diagonals(input, direction, |b, diagonal| {
            let transformed: Vec<_> = (0..self.n)
                .map(|a| {
                    let coefficient =
                        diagonal
                            .iter()
                            .enumerate()
                            .fold(F::ZERO, |sum, (i, &value)| {
                                sum + value * self.powers[self.offset(0, a * i % self.n)]
                            });
                    coefficient * self.inv_n * symbols[b][a]
                })
                .collect();
            (0..self.n)
                .map(|i| {
                    transformed
                        .iter()
                        .enumerate()
                        .fold(F::ZERO, |sum, (a, &value)| {
                            sum + value * self.powers[a * i % self.n]
                        })
                })
                .collect()
        })
    }

    fn convolution(&self, input: &Matrix, direction: Direction) -> Matrix {
        let kernels = match direction {
            Direction::Lap => &self.lap_kernel,
            Direction::Inverse => &self.inv_kernel,
        };
        self.map_diagonals(input, direction, |b, diagonal| {
            (0..self.n)
                .map(|i| {
                    diagonal
                        .iter()
                        .enumerate()
                        .fold(F::ZERO, |sum, (j, &value)| {
                            sum + value * kernels[b][self.offset(i, j)]
                        })
                })
                .collect()
        })
    }

    fn trace_free(&self, input: &Matrix) -> Matrix {
        Matrix::lin(
            input,
            &Matrix::identity(self.n),
            F::ONE,
            -input.trace() * self.inv_n,
        )
    }

    fn check_transforms(&self, rng: &mut SplitMix64) -> Result<(), String> {
        let input = random_matrix(self.n, rng);
        let lap = self.fourier(&input, Direction::Lap);
        if lap != self.convolution(&input, Direction::Lap) || !lap.trace().is_zero() {
            return Err(format!(
                "N={}: Lap Fourier/kernel mismatch or nonzero trace",
                self.n
            ));
        }
        let inverse = self.fourier(&lap, Direction::Inverse);
        if inverse != self.convolution(&lap, Direction::Inverse)
            || inverse != self.trace_free(&input)
            || self.fourier(&inverse, Direction::Lap) != lap
        {
            return Err(format!(
                "N={}: trace-free inverse or Fourier/kernel mismatch",
                self.n
            ));
        }
        Ok(())
    }
}

struct Blocks {
    i: Vec<usize>,
    j: Vec<usize>,
}

impl Blocks {
    fn consecutive(m: usize) -> Self {
        Self {
            i: (0..m).collect(),
            j: (m..2 * m).collect(),
        }
    }

    fn size(&self) -> usize {
        self.i.len()
    }

    fn targets(&self, torus: &Torus, b: usize) -> Vec<(usize, usize)> {
        let mut targets = Vec::new();
        for (x, &row) in self.i.iter().enumerate() {
            for (y, &col) in self.j.iter().enumerate() {
                if torus.offset(row, col) == b {
                    targets.push((x, y));
                }
            }
        }
        targets
    }

    fn read(&self, matrix: &Matrix) -> Matrix {
        let mut block = Matrix::zeros(self.size());
        for (x, &row) in self.i.iter().enumerate() {
            for (y, &col) in self.j.iter().enumerate() {
                block.set(x, y, matrix.get(row, col));
            }
        }
        block
    }

    fn embed_y(&self, n: usize, y: &Matrix) -> Matrix {
        let mut c = Matrix::zeros(n);
        for (x, &row) in self.j.iter().enumerate() {
            for (y_index, &col) in self.j.iter().enumerate() {
                c.set(row, col, y.get(x, y_index));
            }
        }
        c
    }
}

struct Lift {
    rank: usize,
    units: Vec<Matrix>,
}

impl Lift {
    fn certify(torus: &Torus, blocks: &Blocks) -> Result<Self, String> {
        let m = blocks.size();
        let mut units = vec![Matrix::zeros(torus.n); m * m];
        let mut rank = 0;
        for b in 0..torus.n {
            let targets = blocks.targets(torus, b);
            if targets.is_empty() {
                continue;
            }
            let free: Vec<_> = (0..torus.n)
                .filter(|i| !blocks.i.contains(i) && !blocks.j.contains(&torus.offset(*i, b)))
                .collect();
            let mut rows: Vec<_> = targets
                .iter()
                .enumerate()
                .map(|(r, &(x, _))| {
                    let mut row: Vec<_> = free
                        .iter()
                        .map(|&j| torus.lap_kernel[b][torus.offset(blocks.i[x], j)])
                        .collect();
                    row.extend((0..targets.len()).map(|c| F::new(u64::from(c == r))));
                    row
                })
                .collect();
            // Row-reduce [M | Id], then set nonpivot variables to zero for each unit RHS.
            let pivots = row_reduce(&mut rows, free.len());
            if pivots.len() != targets.len() {
                return Err(format!(
                    "N={}, m={m}, diagonal {b}: rank {} of {}",
                    torus.n,
                    pivots.len(),
                    targets.len()
                ));
            }
            rank += pivots.len();
            for (r, pivot) in pivots.into_iter().enumerate() {
                let i = free[pivot];
                for (t, &(x, y)) in targets.iter().enumerate() {
                    units[x * m + y].set(i, torus.offset(i, b), rows[r][free.len() + t]);
                }
            }
        }
        assert_eq!(rank, m * m);
        Ok(Self { rank, units })
    }

    fn encode(&self, x: &Matrix) -> Matrix {
        let mut result = Matrix::zeros(self.units[0].dim());
        for i in 0..x.dim() {
            for j in 0..x.dim() {
                result = Matrix::lin(&result, &self.units[i * x.dim() + j], F::ONE, x.get(i, j));
            }
        }
        result
    }
}

fn from_roots(roots: impl IntoIterator<Item = F>) -> Vec<F> {
    let mut coefficients = vec![F::ONE];
    for root in roots {
        coefficients.push(F::ZERO);
        for k in (1..coefficients.len()).rev() {
            coefficients[k] = coefficients[k - 1] - root * coefficients[k];
        }
        coefficients[0] *= -root;
    }
    coefficients
}

fn evaluate(coefficients: &[F], z: F) -> F {
    coefficients
        .iter()
        .rev()
        .fold(F::ZERO, |sum, &coefficient| sum * z + coefficient)
}

fn interpolation(torus: &Torus, blocks: &Blocks, x: &Matrix) -> Matrix {
    let n = torus.n;
    let mut result = Matrix::zeros(n);
    for b in 0..n {
        let targets = blocks.targets(torus, b);
        if targets.is_empty() {
            continue;
        }
        let h = from_roots(
            blocks
                .i
                .iter()
                .map(|&i| torus.powers[i])
                .chain(blocks.j.iter().map(|&j| torus.powers[(j + b) % n])),
        );
        let h_second: Vec<_> = h
            .iter()
            .enumerate()
            .skip(2)
            .map(|(k, &c)| F::new((k * (k - 1)) as u64) * c)
            .collect();
        let points: Vec<_> = targets
            .iter()
            .map(|&(i, _)| torus.powers[blocks.i[i]])
            .collect();
        let a0 = -((n / 2) as i64);
        let mut poly = vec![F::ZERO; points.len()];
        for (t, (&z, &(i, j))) in points.iter().zip(&targets).enumerate() {
            let basis = from_roots(
                points
                    .iter()
                    .enumerate()
                    .filter_map(|(k, &w)| (k != t).then_some(w)),
            );
            let factor = z.pow((a0 + 2).rem_euclid(n as i64) as u64) * evaluate(&h_second, z);
            let weight = x.get(i, j) / (factor * evaluate(&basis, z));
            for (coefficient, basis_coefficient) in poly.iter_mut().zip(basis) {
                *coefficient += weight * basis_coefficient;
            }
        }
        // Multiply H_b p_b explicitly before evaluating the Laurent polynomial.
        let mut product = vec![F::ZERO; h.len() + poly.len() - 1];
        assert!(
            product.len() <= n,
            "interpolant exceeds the centred Fourier window"
        );
        for (i, &h_coefficient) in h.iter().enumerate() {
            for (j, &p_coefficient) in poly.iter().enumerate() {
                product[i + j] += h_coefficient * p_coefficient;
            }
        }
        for (i, &z) in torus.powers.iter().enumerate() {
            let value = z.pow(a0.rem_euclid(n as i64) as u64) * evaluate(&product, z);
            result.set(i, torus.offset(i, b), value);
        }
    }
    result
}

fn random_matrix(n: usize, rng: &mut SplitMix64) -> Matrix {
    let mut matrix = Matrix::zeros(n);
    for i in 0..n {
        for j in 0..n {
            matrix.set(i, j, F::new(rng.gen_range_usize(PRIME as usize) as u64));
        }
    }
    matrix
}

fn check_lift(
    torus: &Torus,
    blocks: &Blocks,
    a: &Matrix,
    x: &Matrix,
) -> Result<Matrix, &'static str> {
    if blocks
        .i
        .iter()
        .any(|&i| (0..torus.n).any(|j| !a.get(i, j).is_zero()))
    {
        return Err("a row in I did not vanish");
    }
    if blocks
        .j
        .iter()
        .any(|&j| (0..torus.n).any(|i| !a.get(i, j).is_zero()))
    {
        return Err("a column in J did not vanish");
    }
    let lap = torus.fourier(a, Direction::Lap);
    if lap != torus.convolution(a, Direction::Lap) {
        return Err("Lap Fourier and kernel forms disagreed");
    }
    if blocks.read(&lap) != *x {
        return Err("(Lap A)[I,J] did not match X");
    }
    Ok(lap)
}

fn single(torus: &Torus, blocks: &Blocks, lift: &Lift, x: &Matrix, y: &Matrix) -> Matrix {
    let c = blocks.embed_y(torus.n, y);
    let lap_c = torus.fourier(&c, Direction::Lap);
    let delta = Matrix::lin(x, &blocks.read(&lap_c), F::ONE, -F::ONE);
    let s = Matrix::lin(&c, &lift.encode(&delta), F::ONE, F::ONE);
    let w = torus.fourier(&s, Direction::Lap);
    let inv_w = torus.fourier(&w, Direction::Inverse);
    blocks.read(&Matrix::comm(&inv_w, &w)).scale(-F::ONE)
}

fn units(n: usize) -> impl Iterator<Item = (usize, usize, Matrix)> {
    (0..n).flat_map(move |i| (0..n).map(move |j| (i, j, Matrix::unit(n, i, j))))
}

fn check_blocks(
    torus: &Torus,
    blocks: &Blocks,
    rng: &mut SplitMix64,
) -> Result<(usize, usize, usize), String> {
    let m = blocks.size();
    let lift = Lift::certify(torus, blocks)?;
    let y_laps: Vec<_> = if torus.n <= 12 {
        units(m)
            .map(|(_, _, y)| {
                let lap = torus.fourier(&blocks.embed_y(torus.n, &y), Direction::Lap);
                let inv = torus.fourier(&lap, Direction::Inverse);
                (y, lap, inv)
            })
            .collect()
    } else {
        Vec::new()
    };
    let mut polar_pairs = 0;
    let mut lifted_units = 0;
    for (i, j, x) in units(m) {
        let lap_a = check_lift(torus, blocks, &lift.units[i * m + j], &x)
            .map_err(|why| format!("rank lift at X=E[{i},{j}]: {why}"))?;
        check_lift(torus, blocks, &interpolation(torus, blocks, &x), &x)
            .map_err(|why| format!("interpolation at X=E[{i},{j}]: {why}"))?;
        lifted_units += 1;

        if !y_laps.is_empty() {
            let inv_a = torus.fourier(&lap_a, Direction::Inverse);
            for (k, (y, lap_c, inv_c)) in y_laps.iter().enumerate() {
                let polar = Matrix::lin(
                    &Matrix::comm(&inv_a, lap_c),
                    &Matrix::comm(inv_c, &lap_a),
                    -F::ONE,
                    -F::ONE,
                );
                if blocks.read(&polar) != Matrix::mul(&x, y) {
                    return Err(format!(
                        "polar product failed at X=E[{i},{j}], Y=E[{},{}]",
                        k / m,
                        k % m
                    ));
                }
                polar_pairs += 1;
            }
        }
    }
    let x = random_matrix(m, rng);
    let y = random_matrix(m, rng);
    if single(torus, blocks, &lift, &x, &y) != Matrix::mul(&x, &y) {
        return Err("one quadratic evaluation did not return XY".into());
    }
    Ok((lift.rank, lifted_units, polar_pairs))
}

pub struct TorusReport {
    pub n: usize,
    pub m: usize,
    pub ranks: [usize; 3],
    pub consecutive_max: usize,
    pub lifted_units: usize,
    pub polar_pairs: usize,
}

pub fn check_torus_k2() -> Result<Vec<TorusReport>, String> {
    assert!((2..).take_while(|d| d * d <= PRIME).all(|d| PRIME % d != 0));
    let mut reports = Vec::new();
    for n in 3..=24 {
        let m = n / 3;
        let torus = Torus::new(n);
        let mut rng = SplitMix64::new(0x9_4a26 + n as u64);
        torus.check_transforms(&mut rng)?;
        if n >= 4 && (2..=n / 2).all(|d| torus.lap_kernel[0][d].is_zero()) {
            return Err(format!(
                "N={n}: expected a kernel entry beyond the nearest neighbours"
            ));
        }

        let mut shuffled: Vec<_> = (0..n).collect();
        rng.shuffle(&mut shuffled);
        let choices = [
            Blocks::consecutive(m),
            Blocks {
                i: (0..m).map(|i| 3 * i).collect(),
                j: (0..m).map(|j| 3 * j + 1).collect(),
            },
            Blocks {
                i: shuffled[..m].to_vec(),
                j: shuffled[m..2 * m].to_vec(),
            },
        ];
        let mut ranks = [0; 3];
        let mut lifted_units = 0;
        let mut polar_pairs = 0;
        for (index, (blocks, label)) in choices
            .iter()
            .zip(["consecutive", "residue", "random"])
            .enumerate()
        {
            let (rank, lifts, polar) = check_blocks(&torus, blocks, &mut rng)
                .map_err(|why| format!("N={n}, {label} blocks: {why}"))?;
            ranks[index] = rank;
            lifted_units += lifts;
            polar_pairs += polar;
        }
        let consecutive_max = (m..=n / 2)
            .rev()
            .find(|&side| Lift::certify(&torus, &Blocks::consecutive(side)).is_ok())
            .expect("the tested consecutive m already has full rank");
        reports.push(TorusReport {
            n,
            m,
            ranks,
            consecutive_max,
            lifted_units,
            polar_pairs,
        });
    }
    Ok(reports)
}

pub struct OverlapWitness {
    pub x: (usize, usize),
    pub y: (usize, usize),
    pub entry: (usize, usize),
    pub expected: u64,
    pub got: u64,
}

pub fn check_overlap() -> Result<OverlapWitness, String> {
    let torus = Torus::new(6);
    let blocks = Blocks {
        i: vec![0, 1],
        j: vec![1, 2],
    };
    let lift = Lift::certify(&torus, &blocks)?;
    for (i, j, x) in units(blocks.size()) {
        for (k, l, y) in units(blocks.size()) {
            let expected = Matrix::mul(&x, &y);
            let got = single(&torus, &blocks, &lift, &x, &y);
            for r in 0..blocks.size() {
                for c in 0..blocks.size() {
                    if expected.get(r, c) != got.get(r, c) {
                        return Ok(OverlapWitness {
                            x: (i, j),
                            y: (k, l),
                            entry: (r, c),
                            expected: expected.get(r, c).value(),
                            got: got.get(r, c).value(),
                        });
                    }
                }
            }
        }
    }
    Err("expected the one-evaluation identity to fail with overlapping I and J".into())
}

pub fn check_nearest_neighbour() -> Result<u64, String> {
    let torus = Torus::new(4);
    // For N=4, 4 - q^b - q^(-b) has the integer values 2, 4, 6, 4.
    let sigma = [2, 4, 6, 4].map(Rat::from_int);
    let nearest = TorusOpsRat::new(sigma.to_vec(), Rat::NEG_ONE);
    for (b, &weight) in sigma.iter().enumerate() {
        let impulse = Mat::<Rat>::unit(4, 0, torus.offset(0, b));
        let mut expected = impulse.scale(weight);
        for i in [1, 3] {
            expected.set(i, torus.offset(i, b), Rat::NEG_ONE);
        }
        if nearest.lap(&impulse) != expected {
            return Err(format!(
                "nearest-neighbour kernel has a wrong entry at b={b}"
            ));
        }
    }
    let nonlocal = torus.lap_kernel[0][2];
    if nonlocal.is_zero() {
        return Err("Zeitlin kernel unexpectedly zero at N=4, b=0, d=2".into());
    }
    Ok(nonlocal.value())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_torus_lifts_and_products() {
        let reports = check_torus_k2().unwrap();
        assert_eq!(reports.len(), 22);
        for report in reports {
            assert_eq!(report.ranks, [report.m.pow(2); 3]);
            assert_eq!(report.consecutive_max, report.n / 2, "N={}", report.n);
            assert_eq!(report.lifted_units, 3 * report.m.pow(2));
            let expected_pairs = if report.n <= 12 {
                3 * report.m.pow(4)
            } else {
                0
            };
            assert_eq!(report.polar_pairs, expected_pairs);
        }
    }

    #[test]
    fn overlap_and_nearest_neighbour_controls() {
        let witness = check_overlap().unwrap();
        assert_ne!(witness.expected, witness.got);
        assert_ne!(check_nearest_neighbour().unwrap(), 0);
    }
}

//! Counts of unordered pairs crossing cell boundaries on a finite lattice.

use crate::rat::Rat;

const M: usize = 12;

#[derive(Debug, Default, PartialEq, Eq)]
pub struct PairCounts {
    pub collisions: i128,
    pub separations: i128,
}

impl PairCounts {
    pub fn net(&self) -> i128 {
        self.collisions - self.separations
    }
}

#[derive(Debug)]
pub struct CellReport {
    pub g: usize,
    pub shear: PairCounts,
    pub second_bijection: PairCounts,
    pub contraction: PairCounts,
}

fn check_map(
    g: usize,
    label: &str,
    map: impl Fn(usize, usize) -> (usize, usize),
    expect_bijection: bool,
    expected_net: i128,
) -> Result<PairCounts, String> {
    let width = M / g;
    let k = g * g;
    let cell_size = (width * width) as i128;
    let cell = |a, b| a / width * g + b / width;
    let mut hits = [0; M * M];
    let mut transitions = vec![vec![0i128; k]; k];
    let mut histories = Vec::with_capacity(M * M);
    for a in 0..M {
        for b in 0..M {
            let (x, y) = map(a, b);
            let (source, target) = (cell(a, b), cell(x, y));
            hits[x * M + y] += 1;
            transitions[source][target] += 1;
            histories.push((source, target));
        }
    }

    // Bijections visit every lattice point once. Their transition counts have row and column sums s,
    // so division by s makes the transition matrix doubly stochastic.
    let context = format!("{label} on the {g}x{g} grid");
    let bijective = hits.iter().all(|&count| count == 1);
    let incoming: Vec<i128> = (0..k)
        .map(|target| transitions.iter().map(|row| row[target]).sum())
        .collect();
    if bijective != expect_bijection
        || transitions
            .iter()
            .any(|row| row.iter().sum::<i128>() != cell_size)
        || incoming.iter().sum::<i128>() != k as i128 * cell_size
        || (expect_bijection && incoming.iter().any(|&count| count != cell_size))
    {
        return Err(format!("{context}: unexpected point or cell occupancies"));
    }

    // Each unordered pair contributes only if its membership in a common cell changes.
    let mut pairs = PairCounts::default();
    for (i, &(source, target)) in histories.iter().enumerate() {
        for &(other_source, other_target) in &histories[..i] {
            match (source == other_source, target == other_target) {
                (false, true) => pairs.collisions += 1,
                (true, false) => pairs.separations += 1,
                _ => {}
            }
        }
    }

    // The pair-count difference is half the change in the sum of squared occupancies.
    let sum_sq: i128 = incoming.iter().map(|&count| count * count).sum();
    let variance = Rat::new(sum_sq - k as i128 * cell_size * cell_size, 2);
    if pairs.net() != expected_net || Rat::from_int(pairs.net()) != variance {
        return Err(format!(
            "{context}: net count {} disagrees with {expected_net} or {variance}",
            pairs.net()
        ));
    }
    Ok(pairs)
}

/// Two volume-preserving maps balance collisions and separations. The specified contraction
/// changes the occupancies only when a cell boundary splits a pair of adjacent points.
pub fn check_cells() -> Result<Vec<CellReport>, String> {
    let mut reports = Vec::new();
    for (g, contraction_net) in [(2, 0), (3, 0), (4, 72)] {
        let shear = check_map(g, "shear", |a, b| ((a + b) % M, b), true, 0)?;
        let second_bijection = check_map(
            g,
            "second bijection",
            |a, b| ((2 * a + b) % M, (a + b) % M),
            true,
            0,
        )?;
        let contraction = check_map(
            g,
            "contraction",
            |a, b| (a - a % 2, b),
            false,
            contraction_net,
        )?;
        // The 2x2 shear exchanges exactly 1260 pairs in each direction.
        if g == 2 && (shear.collisions, shear.separations) != (1260, 1260) {
            return Err("2x2 shear: expected 1260 collisions and 1260 separations".into());
        }
        reports.push(CellReport {
            g,
            shear,
            second_bijection,
            contraction,
        });
    }
    Ok(reports)
}

#[cfg(test)]
mod tests {
    // The two bijections balance all grids. Only width-three cells detect net contraction.
    #[test]
    fn exact_cell_collision_and_separation_counts() {
        let reports = super::check_cells().expect("cell checks failed");
        let counts: Vec<_> = reports
            .iter()
            .map(|r| {
                (
                    r.g,
                    (r.shear.collisions, r.shear.separations),
                    (
                        r.second_bijection.collisions,
                        r.second_bijection.separations,
                    ),
                    (r.contraction.collisions, r.contraction.separations),
                )
            })
            .collect();
        assert_eq!(
            counts,
            [
                (2, (1260, 1260), (1908, 1908), (0, 0)),
                (3, (540, 540), (828, 828), (0, 0)),
                (4, (288, 288), (448, 448), (216, 144)),
            ]
        );
    }
}

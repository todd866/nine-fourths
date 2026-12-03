//! Flattening ranks of ring tensors computed by exact rational elimination.

use crate::rat::Rat;

#[derive(Debug)]
pub struct RingReport {
    pub parties: usize,
    pub wire_size: usize,
    pub flattening_rank: usize,
}

fn flatten(parties: usize, wire_size: usize, row_parties: &[usize]) -> Vec<Vec<Rat>> {
    let local_dim = wire_size * wire_size;
    let rows = local_dim.pow(row_parties.len() as u32);
    let cols = local_dim.pow((parties - row_parties.len()) as u32);
    let mut matrix = vec![vec![Rat::ZERO; cols]; rows];
    let mut wires = vec![0; parties];

    // Each assignment contributes one basis tensor. Encode the two incident wires at each party.
    for mut assignment in 0..wire_size.pow(parties as u32) {
        for wire in &mut wires {
            *wire = assignment % wire_size;
            assignment /= wire_size;
        }
        let (mut row, mut col) = (0, 0);
        for party in 0..parties {
            let previous = (party + parties - 1) % parties;
            let index = wires[previous] * wire_size + wires[party];
            let side = if row_parties.contains(&party) {
                &mut row
            } else {
                &mut col
            };
            *side = *side * local_dim + index;
        }
        matrix[row][col] += Rat::ONE;
    }
    matrix
}

fn rank(mut matrix: Vec<Vec<Rat>>) -> usize {
    let mut rank = 0;
    for col in 0..matrix[0].len() {
        let Some(pivot) = (rank..matrix.len()).find(|&row| matrix[row][col] != Rat::ZERO) else {
            continue;
        };
        matrix.swap(rank, pivot);
        let (used, remaining) = matrix.split_at_mut(rank + 1);
        let pivot_row = &used[rank];

        // Each nonzero pivot adds one independent row and clears its column below.
        for row in remaining {
            if row[col] != Rat::ZERO {
                let factor = row[col] / pivot_row[col];
                for (entry, &pivot_entry) in row[col..].iter_mut().zip(&pivot_row[col..]) {
                    *entry -= factor * pivot_entry;
                }
            }
        }
        rank += 1;
        if rank == matrix.len() {
            break;
        }
    }
    rank
}

/// Even rings attain the index-assignment upper bound. For the triangle every single-party
/// flattening has rank equal to that party's dimension.
pub fn check_rings() -> Result<Vec<RingReport>, String> {
    let mut reports = Vec::new();
    for parties in [2usize, 4, 3] {
        for wire_size in [2usize, 3] {
            let flattening_rank = if parties == 3 {
                // Check each cut to verify the best single-party bound and its cyclic symmetry.
                let expected = wire_size.pow(2);
                let mut best = 0;
                for party in 0..parties {
                    let got = rank(flatten(parties, wire_size, &[party]));
                    if got != expected {
                        return Err(format!("triangle n={wire_size}, party {party}: rank {got}, expected {expected}"));
                    }
                    best = best.max(got);
                }
                best
            } else {
                // Alternating parties on an even cycle see all the wires on each side of the cut.
                let even: Vec<_> = (0..parties).step_by(2).collect();
                let got = rank(flatten(parties, wire_size, &even));
                let expected = wire_size.pow(parties as u32);
                if got != expected {
                    return Err(format!(
                        "even ring k={parties}, n={wire_size}: rank {got}, expected {expected}"
                    ));
                }
                got
            };
            reports.push(RingReport {
                parties,
                wire_size,
                flattening_rank,
            });
        }
    }
    Ok(reports)
}

#[cfg(test)]
mod tests {
    use super::*;

    // The computed bounds are sharp for even rings and equal the local dimension for triangles.
    #[test]
    fn exact_ring_flattening_ranks() {
        let reports = check_rings().expect("ring checks failed");
        let ranks: Vec<_> = reports
            .iter()
            .map(|r| (r.parties, r.wire_size, r.flattening_rank))
            .collect();
        assert_eq!(
            ranks,
            [
                (2, 2, 4),
                (2, 3, 9),
                (4, 2, 16),
                (4, 3, 81),
                (3, 2, 4),
                (3, 3, 9)
            ]
        );
    }

    // A dependent rectangular example exercises row swaps and a nontrivial rational multiplier.
    #[test]
    fn ring_elimination_handles_dependent_rows() {
        let matrix = [
            [0, 1, 2, 0, 1],
            [2, 1, 0, 3, 0],
            [1, 1, 1, 1, 2],
            [3, 2, 1, 4, 2],
        ]
        .map(|row| row.map(Rat::from_int).to_vec());
        assert_eq!(rank(Vec::from(matrix)), 3);
    }
}

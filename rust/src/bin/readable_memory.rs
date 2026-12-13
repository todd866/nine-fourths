//! Exhaustive finite check of ReadableMemory.block and ReadableSharp.sharp.
//! The language has a single marker at any integer position. For a finite
//! window the words are all zeroes or have one 1. Initial memory is zero.

type Table<const M: usize> = [[usize; M]; 2];

fn decode_table<const M: usize>(mut i: usize) -> Table<M> {
    std::array::from_fn(|_| {
        std::array::from_fn(|_| {
            let v = i % M;
            i /= M;
            v
        })
    })
}

fn permutation(row: &[usize]) -> bool {
    row.iter().enumerate().all(|(i, x)| !row[..i].contains(x))
}

// Evaluate every compatible (old register, observation) pair at each
// sample. Only a blank prefix permits a new marker. Every prefix permits
// zero. A bit mask represents the reachable memory states, not a prior.
fn horizon<const M: usize>(u: &Table<M>) -> usize {
    assert!((2..usize::BITS as usize).contains(&M));
    let mut blank = 0;
    let mut states = 1usize;
    for k in 0..M {
        let next = u[0]
            .iter()
            .enumerate()
            .filter(|(i, _)| states & (1 << i) != 0)
            .fold(0usize, |mask, (_, v)| mask | (1 << v));
        let mark = 1 << u[1][blank];
        if next.count_ones() < states.count_ones() || next & mark != 0 {
            return k;
        }
        states = next | mark;
        blank = u[0][blank];
    }
    M
}

fn witness<const M: usize>() -> Table<M> {
    let mut u = [std::array::from_fn(|i| i); 2];
    u[0][1..].rotate_left(1);
    u[1].swap(0, 1);
    u
}

fn survey<const M: usize>() -> (usize, usize) {
    let total = M.pow(2 * M as u32);
    let mut best = 0;
    let mut reversible_best = 0;
    for i in 0..total {
        let u = decode_table::<M>(i);
        let h = horizon(&u);
        best = best.max(h);
        if h == M - 1 && u.iter().all(|r| permutation(r)) {
            reversible_best += 1;
        }
    }
    assert_eq!(best, M - 1);
    assert_eq!(horizon(&witness::<M>()), best);
    assert!(reversible_best > 0);
    println!("{M},{total},{best},{reversible_best}");
    (best, reversible_best)
}

fn main() {
    println!("states,tables,longest_readable_lossless_prefix,permutations_attaining_bound");
    survey::<2>();
    survey::<3>();
    survey::<4>();
    survey::<5>();
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exhaustive_small() {
        assert_eq!(survey::<2>(), (1, 2));
        survey::<3>();
        survey::<4>();
    }

    #[test]
    fn parity_and_overwrite() {
        assert_eq!(horizon(&[[0, 1], [1, 0]]), 1);
        assert_eq!(horizon(&[[0, 0], [1, 1]]), 1);
        assert_eq!(horizon(&[[0, 1], [0, 1]]), 0);
    }

    #[test]
    fn explicit_words() {
        const M: usize = 16;
        let u = witness::<M>();
        assert!(u.iter().all(|r| permutation(r)));
        for marker in 0..=M {
            let mut state = 0;
            for k in 0..M {
                state = u[usize::from(k == marker)][state];
                assert_eq!(state == 1, k == marker || (marker == 0 && k == M - 1));
            }
        }
        assert_eq!(horizon(&u), M - 1);
    }
}

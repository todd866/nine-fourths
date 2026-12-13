//! Exact integer checks for DetectorCone, ProbeFamily and DetectorSelection.
//! All quadratures come from four nonnegative measured intensities.
//! Fixed small Gaussian integer examples fit comfortably in i128.

type Z = [i128; 2];
type Pair = [Z; 2];
type Record = [i128; 4];
const ZERO: Z = [0, 0];
const ONE: Z = [1, 0];
const I: Z = [0, 1];

fn plus([x, y]: Z, [a, b]: Z) -> Z {
    [x + a, y + b]
}
fn mul([x, y]: Z, [a, b]: Z) -> Z {
    [x * a - y * b, x * b + y * a]
}
fn sq([x, y]: Z) -> i128 {
    x * x + y * y
}
fn read([a, b]: Pair, [z, w]: Pair) -> i128 {
    sq(plus(mul(a, z), mul(b, w)))
}
fn table(pulses: &[Pair]) -> Record {
    let measure = |probe: Pair| pulses.iter().map(|&pulse| read(pulse, probe)).sum::<i128>();
    let a = measure([ONE, ZERO]);
    let b = measure([ZERO, ONE]);
    [
        a + b,
        a - b,
        measure([ONE, ONE]) - a - b,
        measure([I, ONE]) - a - b,
    ]
}
fn gap([t, x, y, z]: Record) -> i128 {
    t * t - x * x - y * y - z * z
}

// Exactly twice the predicted intensity. Remains integral even for differences.
#[cfg(test)]
fn predict([t, x, y, z]: Record, [u, v]: Pair) -> i128 {
    (t + x) * sq(u)
        + (t - x) * sq(v)
        + 2 * y * (u[0] * v[0] + u[1] * v[1])
        + 2 * z * (u[1] * v[0] - u[0] * v[1])
}
fn family(x: &[Z]) -> Vec<Record> {
    x.iter().skip(1).map(|&v| table(&[[x[0], v]])).collect()
}

// After fixing a reference, return conj(x[0])*x[i] for each i.
// No access to amplitudes here. A dark reference gives no reconstruction.
fn relative(rows: &[Record]) -> Option<Vec<Z>> {
    let r = rows.first()?;
    let anchor = (r[0] + r[1]) / 2;
    if anchor <= 0 {
        return None;
    }
    let mut state = vec![[anchor, 0]];
    for &[t, d, u, v] in rows {
        if t + d != 2 * anchor || gap([t, d, u, v]) != 0 || t < 0 || u % 2 != 0 || v % 2 != 0 {
            return None;
        }
        state.push([u / 2, v / 2]);
    }
    Some(state)
}

fn defect(f: impl Fn(&[usize]) -> i128) -> i128 {
    f(&[0, 1, 2]) + f(&[0]) + f(&[1]) + f(&[2]) - f(&[0, 1]) - f(&[0, 2]) - f(&[1, 2])
}

fn two_mode(ids: &[usize]) -> i128 {
    let pulses = [[ONE, ZERO], [ZERO, ONE], [I, ONE]];
    gap(table(&ids.iter().map(|&i| pulses[i]).collect::<Vec<_>>()))
}

// Three orthogonal pulses in three modes. Their sum is diagonal and
// its determinant is the product of the three measured intensities.
fn three_mode(ids: &[usize]) -> i128 {
    (0..3)
        .map(|i| ids.iter().filter(|&&k| k == i).count() as i128)
        .product()
}

fn main() {
    println!("modes,single,pair,triple,third_order_residual");
    for (d, f) in [(2, two_mode as fn(&[usize]) -> i128), (3, three_mode)] {
        println!(
            "{d},{},{},{},{}",
            f(&[0]),
            f(&[0, 1]),
            f(&[0, 1, 2]),
            defect(f)
        );
    }
    let x = [ONE, ZERO];
    let y = [ZERO, ONE];
    println!("state,current_scalar,after_same_pulse");
    for (name, p) in [("first", x), ("second", y)] {
        println!("{name},{},{}", gap(table(&[p])), gap(table(&[p, x])));
    }
    let a = [ONE, I, [2, 1], [3, -1]];
    let b = [ONE, I, [2, 1], [3, 1]];
    let x = family(&a);
    let y = family(&b);
    println!("first_two_agree,all_three_agree,relative_states_agree");
    println!(
        "{},{},{}",
        x[..2] == y[..2],
        x == y,
        relative(&x) == relative(&y)
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    const GRID: [Z; 7] = [ZERO, ONE, I, [-1, 0], [1, -1], [2, 1], [-1, 2]];
    #[test]
    fn exact_tables_and_boundary() {
        let pulses: Vec<_> = GRID
            .iter()
            .flat_map(|&a| GRID.iter().map(move |&b| [a, b]))
            .collect();
        for &p in &pulses {
            assert_eq!(gap(table(&[p])), 0);
            for &q in &pulses {
                let t = table(&[p, q]);
                let [a, b] = p;
                let [c, d] = q;
                let [re, im] = mul(b, c);
                let det = plus(mul(a, d), [-re, -im]);
                assert_eq!(gap(t), 4 * sq(det));
                for &probe in &pulses {
                    assert_eq!(predict(t, probe), 2 * (read(p, probe) + read(q, probe)));
                }
            }
        }
    }
    #[test]
    fn common_reference() {
        for &a in GRID.iter().skip(1) {
            for &b in &GRID {
                for &c in &GRID {
                    let x = [a, b, c];
                    let data = family(&x);
                    assert_eq!(data, family(&x.map(|z| mul(I, z))));
                    let recovered = relative(&data).unwrap();
                    assert_eq!(recovered, x.map(|z| mul([a[0], -a[1]], z)));
                }
            }
        }
    }
    #[test]
    fn dark_or_incomplete() {
        let x = family(&[ZERO, ONE, ONE]);
        let y = family(&[ZERO, ONE, I]);
        assert_eq!(x, y);
        assert!(relative(&x).is_none());
        for n in 0..64 {
            let mut a = vec![ONE; n + 2];
            let before = family(&a);
            a[n + 1] = I;
            let after = family(&a);
            assert_eq!(before[..n], after[..n]);
            assert_ne!(before, after);
        }
    }
    #[test]
    fn one_more_pulse() {
        let a = [ONE, ZERO];
        let b = [ZERO, ONE];
        assert_eq!(gap(table(&[a])), gap(table(&[b])));
        assert_eq!(gap(table(&[a, a])), 0);
        assert_eq!(gap(table(&[b, a])), 4);
        let probes = [[ZERO, ZERO], a, b, [ONE, ONE], [ONE, I]];
        // On all sums of two grid pulses, the five scalar answers label
        // the table uniquely. Collisions are allowed for equal tables.
        let mut seen = std::collections::BTreeMap::new();
        let pulses: Vec<_> = GRID
            .iter()
            .flat_map(|&a| GRID.iter().map(move |&b| [a, b]))
            .collect();
        for &p in &pulses {
            for &q in &pulses {
                let answers = probes.map(|t| gap(table(&[p, q, t])));
                let record = table(&[p, q]);
                if let Some(old) = seen.insert(answers, record) {
                    assert_eq!(old, record);
                }
            }
        }
    }

    #[test]
    fn two_versus_three() {
        assert_eq!(defect(two_mode), 0);
        assert_eq!(defect(three_mode), 1);
        assert_eq!(three_mode(&[0, 1]), 0);
        assert_eq!(three_mode(&[0, 1, 2]), 1);
    }
}

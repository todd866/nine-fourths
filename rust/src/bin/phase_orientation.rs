//! Deterministic numerical checks of RegistrationSpine.Orientation.
//! Decoder inputs are measured overlaps. Phases are used only to generate
//! test cases and score the answers. A finite grid does not prove the bound.
use std::f64::consts::{FRAC_PI_2, PI, TAU};

type Sample = [f64; 4];
const ETA: f64 = 0.01;
const TOL: f64 = 1e-11;

fn weight(c: f64) -> f64 {
    1.0 + 0.5 * c.min(0.0)
}
fn pair(a: f64, b: f64) -> f64 {
    weight((b - a).cos())
}
fn sample(refs: Sample, x: f64) -> Sample {
    refs.map(|a| pair(a, x))
}
fn contrast(t: Sample) -> (f64, f64) {
    (2.0 * (t[0] - t[1]), 2.0 * (t[2] - t[3]))
}
fn turn(t: Sample, w: Sample) -> f64 {
    let (tx, ty) = contrast(t);
    let (wx, wy) = contrast(w);
    tx * wy - ty * wx
}

struct Decoder {
    cross: f64,
    width: f64,
}
impl Decoder {
    fn new(cross: f64) -> Option<Self> {
        let width = (1.0 - cross * cross).sqrt();
        (width > 0.0).then_some(Self { cross, width })
    }
    fn axes(&self, t: Sample) -> (f64, f64) {
        let (x, y) = contrast(t);
        (
            x.clamp(-1.0, 1.0),
            ((y - self.cross * x) / self.width).clamp(-1.0, 1.0),
        )
    }
    fn estimate(&self, t: Sample, w: Sample) -> f64 {
        let (tx, ty) = self.axes(t);
        let (wx, wy) = self.axes(w);
        weight(tx * wx + ty * wy)
    }
    fn bound(&self, error: f64) -> f64 {
        4.0 * error * (1.0 + (1.0 + self.cross.abs()) / self.width)
    }
}

fn corrupt(t: Sample, bits: u8) -> Sample {
    std::array::from_fn(|k| t[k] + if bits & (1 << k) == 0 { -ETA } else { ETA })
}

fn sweep(angle: f64, offset: f64) -> (f64, f64) {
    let refs = [0.0, PI + offset, angle, angle + PI - offset];
    let calibration = pair(refs[0], refs[2]);
    let cross = if offset == 0.0 {
        2.0 * (calibration - pair(refs[1], refs[2]))
    } else {
        assert!(0.5 < calibration && calibration < 1.0);
        2.0 * (calibration - 1.0)
    };
    let tau = pair(refs[0], refs[1]).max(pair(refs[2], refs[3])) - 0.5;
    let decoder = Decoder::new(cross).expect("independent references");
    let bound = decoder.bound(ETA + tau.sqrt());
    let mut worst = 0.0_f64;
    for i in 0..24 {
        for j in 0..24 {
            let (x, y) = (TAU * i as f64 / 24.0, TAU * j as f64 / 24.0);
            let (t, w) = (sample(refs, x), sample(refs, y));
            let target = pair(x, y);
            if offset == 0.0 {
                assert!((decoder.estimate(t, w) - target).abs() < TOL);
                assert!((turn(t, w) - (y - x).sin() * angle.sin()).abs() < TOL);
                let reflected = refs.map(|a| -a);
                assert_eq!(t, sample(reflected, -x));
                assert_eq!(w, sample(reflected, -y));
            }
            for mask in 0..=u8::MAX {
                let out = decoder.estimate(corrupt(t, mask), corrupt(w, mask >> 4));
                let error = (out - target).abs();
                assert!(error <= bound + TOL);
                worst = worst.max(error);
            }
        }
    }
    (worst, bound)
}

fn main() {
    println!("angle_deg,back_offset_rad,max_grid_error,proved_bound");
    for (angle, offset) in [
        (FRAC_PI_2, 0.0),
        (2.0 * PI / 3.0, 0.0),
        (2.0 * PI / 3.0, 0.01),
    ] {
        let (worst, bound) = sweep(angle, offset);
        println!(
            "{:.1},{offset:.3},{worst:.8},{bound:.8}",
            angle.to_degrees()
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn perturbed_endpoints() {
        for (angle, offset) in [
            (FRAC_PI_2, 0.0),
            (2.0 * PI / 3.0, 0.0),
            (2.0 * PI / 3.0, 0.01),
        ] {
            let (worst, bound) = sweep(angle, offset);
            assert!(worst > 0.0 && bound < 0.25);
        }
    }
    #[test]
    fn calibration_collapse() {
        assert!(Decoder::new(1.0).is_none() && Decoder::new(-1.0).is_none());
        for angle in [0.0, (4.0 * ETA).asin(), PI - (4.0 * ETA).asin(), PI] {
            let refs = [0.0, PI, angle, angle + PI];
            let mid = 1.0 - angle.sin().abs() / 4.0;
            let common = [1.0, 1.0, mid, mid];
            for x in [FRAC_PI_2, -FRAC_PI_2] {
                assert!(sample(refs, x)
                    .iter()
                    .zip(common)
                    .all(|(a, b)| (a - b).abs() <= ETA + TOL));
            }
            assert_eq!(pair(FRAC_PI_2, FRAC_PI_2), 1.0);
            assert_eq!(pair(FRAC_PI_2, -FRAC_PI_2), 0.5);
        }
    }

    type Record = [f64; 4];

    // Prepare a boundary record, then read it using only the two amplitudes
    // and the unsigned samples. The reference sign enters preparation alone.
    fn prepare(k: Record, refs: Sample, decoder: &Decoder) -> Record {
        let [i, d, y, z] = k;
        let a = ((i + d) / 2.0).sqrt();
        let q = ((i - d) / 2.0).sqrt();
        let phase = z.atan2(y) * (refs[2] - refs[0]).sin().signum();
        let (t, w) = (sample(refs, 0.0), sample(refs, phase));
        let (tx, ty) = decoder.axes(t);
        let (wx, wy) = decoder.axes(w);
        let b = q * (tx * wx + ty * wy);
        let r = q * turn(t, w) / decoder.width;
        [
            a * a + b * b + r * r,
            a * a - b * b - r * r,
            2.0 * a * b,
            2.0 * a * r,
        ]
    }

    // Four linear and ten symmetric quadratic coefficients. No metric
    // constraint is used to build or row-reduce the design matrix.
    fn row(k: Record) -> [f64; 14] {
        let mut out = [0.0; 14];
        out[..4].copy_from_slice(&k);
        let mut at = 4;
        for i in 0..4 {
            for j in i..4 {
                out[at] = k[i] * k[j];
                at += 1;
            }
        }
        out
    }

    fn rank(mut rows: Vec<[f64; 14]>, start: usize) -> usize {
        let mut n = 0;
        for col in start..14 {
            let Some(pivot) =
                (n..rows.len()).max_by(|&i, &j| rows[i][col].abs().total_cmp(&rows[j][col].abs()))
            else {
                break;
            };
            if rows[pivot][col].abs() <= TOL {
                continue;
            }
            rows.swap(n, pivot);
            let base = rows[n];
            for r in &mut rows[n + 1..] {
                let scale = r[col] / base[col];
                for j in col..14 {
                    r[j] -= scale * base[j];
                }
            }
            n += 1;
        }
        n
    }

    #[test]
    fn record_design() {
        for degree in -179..=179 {
            if degree == 0 {
                continue;
            }
            let angle = (degree as f64).to_radians();
            let refs = [0.0, PI, angle, angle + PI];
            let decoder = Decoder::new(contrast(sample(refs, angle)).0).unwrap();
            let t = decoder.width / 2.0;
            let mut design = Vec::new();
            for i in 1..4 {
                for sign in [1.0, -1.0] {
                    let mut k = [1.0, 0.0, 0.0, 0.0];
                    k[i] = sign;
                    design.push(k);
                }
            }
            for (i, j) in [(1, 2), (1, 3), (2, 3)] {
                let mut k = [1.0 + t * t, 0.0, 0.0, 0.0];
                k[i] = 1.0 - t * t;
                k[j] = 2.0 * t;
                design.push(k);
            }
            for i in [0, 2, 4, 1] {
                design.push(design[i].map(|a| 2.0 * a));
            }
            let mut rows = Vec::new();
            for k in design {
                let read = prepare(k, refs, &decoder);
                assert!(read.iter().zip(k).all(|(u, v)| (u - v).abs() < TOL));
                rows.push(row(read));
            }
            assert_eq!(rank(rows[..9].to_vec(), 4), 9);
            assert_eq!(rank(rows.clone(), 0), 13);
            // The balanced point distinguishes the remaining free scale.
            rows.push(row([1.0, 0.0, 0.0, 0.0]));
            assert_eq!(rank(rows, 0), 14);
        }
    }
}

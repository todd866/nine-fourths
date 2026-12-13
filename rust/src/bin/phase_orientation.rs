//! Deterministic checks of Orientation and the reversible phase experiment.
//! Run with --phase-loops for the finite and local response comparison.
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

type Record = [f64; 4];

// The second axis is available to the detector but unused here.
// Execute both words on a mutable state. No derivative is used for reads.
fn phase_loop(q: &mut Record, r: &mut f64, x: Record, y: Record, h: f64, reverse: bool) {
    let refs = [0.0, PI, FRAC_PI_2, PI + FRAC_PI_2];
    for step in 0..4 {
        let shift = (step % 2 == 0) != reverse;
        let signed = if step < 2 { h } else { -h };
        for i in 0..4 {
            if shift {
                q[i] += signed * x[i];
            } else {
                *r += signed * y[i] * contrast(sample(refs, q[i])).0;
            }
        }
    }
}

fn paired(q: Record, k: Record) -> f64 {
    let mut sum = 0.0;
    for h in [FRAC_PI_2, -FRAC_PI_2] {
        let mut start = q;
        let mut r = 0.0;
        phase_loop(&mut start, &mut r, k, k, h, false);
        sum += r;
    }
    sum / PI
}

// Recover the four diagonal coefficients using eight register readings.
// This decoder does not receive the phases or assume any choice of signs.
fn recover(mut read: impl FnMut(Record) -> f64) -> Record {
    let b = [1.0, 0.0, 0.0, 0.0];
    let first = read(b);
    let mut gains = [first; 4];
    for (i, gain) in gains.iter_mut().enumerate().skip(1) {
        let mut axis = b;
        axis[i] = 1.0;
        *gain = read(axis) - first;
    }
    gains
}

fn loop_demo() {
    let k = [5.0, 3.0, 4.0, 0.0];
    let t = FRAC_PI_2;
    println!("preparation,strength,gain0,gain1,gain2,gain3,local_prediction,finite_reading,reading_per_strength_squared");
    for (name, start) in [
        ("opposite", [-t, t, t, t]),
        ("one_even_path", [-t, -t, t, t]),
        ("aligned", [-t; 4]),
        ("zero_gain", [0.0, PI, PI, PI]),
    ] {
        let [a, b, c, d] = recover(|mask| paired(start, mask));
        let local = a * k[0] * k[0] + b * k[1] * k[1] + c * k[2] * k[2] + d * k[3] * k[3];
        for h in [0.0001, 0.001, 0.01, 0.1, t, PI] {
            let mut q = start;
            let mut r = 0.0;
            phase_loop(&mut q, &mut r, k, k, h, false);
            let scaled = r / (h * h);
            println!("{name},{h:.12},{a:.8},{b:.8},{c:.8},{d:.8},{local:.8},{r:.14},{scaled:.10}");
        }
    }
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("--phase-loops") {
        return loop_demo();
    }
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

    #[test]
    fn local_phase_response() {
        let x = [1.25, 0.5, -0.75, 0.25];
        let y = [0.625, -0.25, 0.75, 0.5];
        for j in -16..=16 {
            let a = j as f64 * PI / 16.0;
            let star = [a, a + PI, a - PI, a + 3.0 * PI];
            let unbalanced = [a, a + 0.75, -a, a - 0.45];
            for start in [star, unbalanced] {
                for probe in [x, y] {
                    let gain: f64 = (0..4).map(|i| -start[i].sin() * x[i] * probe[i]).sum();
                    if start == star {
                        let mixed =
                            x[0] * probe[0] - x[1] * probe[1] - x[2] * probe[2] - x[3] * probe[3];
                        assert!((gain + a.sin() * mixed).abs() < TOL);
                    }
                    for h in [0.125, -0.125, 0.001, -0.001] {
                        let mut q = start;
                        let mut r = 0.0;
                        phase_loop(&mut q, &mut r, x, probe, h, false);
                        let budget: f64 = (0..4)
                            .map(|i| 0.5 * h.abs() * x[i] * x[i] * probe[i].abs())
                            .sum();
                        assert!((r / (h * h) - gain).abs() <= budget + TOL);
                        phase_loop(&mut q, &mut r, x, probe, h, true);
                        assert!(r.abs() < TOL);
                        assert!((0..4).all(|i| (q[i] - start[i]).abs() < TOL));
                    }
                }
            }
        }
    }

    #[test]
    fn quarter_turn_certificates() {
        let k = [5.0, 3.0, 4.0, 0.0];
        let mut phases = [-FRAC_PI_2, FRAC_PI_2, FRAC_PI_2, FRAC_PI_2];
        let mut r = 0.0;
        phase_loop(&mut phases, &mut r, k, k, FRAC_PI_2, false);
        assert!((r - 4.0 * PI).abs() < TOL);

        for j in 0..64 {
            let a = j as f64 * TAU / 64.0;
            for mask in 0..8 {
                let mut q = [a; 4];
                for i in 1..4 {
                    if mask & (1 << (i - 1)) != 0 {
                        q[i] += PI;
                    }
                }
                let mut runs = 0;
                let gains = recover(|axis| {
                    runs += 2;
                    paired(q, axis)
                });
                assert_eq!(runs, 8);
                let reference = gains[0];
                let worst = gains[1..]
                    .iter()
                    .map(|g| (g + reference).abs())
                    .fold(0.0, f64::max);
                let estimate: f64 = (0..4).map(|i| gains[i] * k[i] * k[i]).sum();
                for i in 0..4 {
                    assert!((gains[i] + q[i].sin()).abs() < TOL);
                }
                let actual: f64 = (0..4).map(|i| -q[i].sin() * k[i] * k[i]).sum();
                assert!((estimate - actual).abs() < TOL);
                assert!(actual.abs() <= 25.0 * worst + TOL);
                if reference.abs() > TOL {
                    assert_eq!(worst < TOL, mask == 7);
                } else {
                    assert!(worst < TOL);
                }
            }
        }
    }

    #[test]
    fn alias_and_signature() {
        let b = [1.0, 0.0, 0.0, 0.0];
        for h in [0.001, 0.1, FRAC_PI_2, PI, 1.5 * PI, TAU] {
            let mut q = [-FRAC_PI_2, FRAC_PI_2, FRAC_PI_2, FRAC_PI_2];
            let mut r = 0.0;
            phase_loop(&mut q, &mut r, b, b, h, false);
            assert!((r - h * h.sin()).abs() < TOL);
            if h == PI {
                assert!(r.abs() < TOL);
            }
            let k = [1.0, 0.6, 0.8, 0.0];
            let mut null = 0.0;
            phase_loop(&mut q, &mut null, k, k, h, false);
            if h == PI {
                assert!(null < -1.0);
            }
        }
    }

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

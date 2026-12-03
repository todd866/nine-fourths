//! Exact rational checks for the polynomial certificates of tripod optimality.

use crate::rat::Rat;

const TWO: Rat = Rat::from_int(2);
const FOUR: Rat = Rat::from_int(4);
const EIGHT: Rat = Rat::from_int(8);

#[derive(Debug)]
pub struct TripodReport {
    pub arm_triples: usize,
    pub active_triples: usize,
    pub flat_triples: usize,
    pub wire_rates: Vec<(Rat, [Rat; 3])>,
    pub flat_ratios: Vec<(i128, Rat)>,
    pub unclipped_witness: (Rat, Rat),
    pub volume_law_witness: (Rat, Rat),
    pub wrong_arm_witness: (Rat, Rat),
}

fn square(x: Rat) -> Rat {
    x * x
}

fn dstar(arms @ [a, b, c]: [Rat; 3]) -> Rat {
    // A vanishing arm removes the harmonic correction to the sum of the arms.
    if arms.contains(&Rat::ZERO) {
        a + b + c
    } else {
        a + b + c - (a.inv() + b.inv() + c.inv()).inv()
    }
}

fn wire_lengths([a, b, c]: [Rat; 3]) -> [Rat; 3] {
    [a + b, b + c, c + a]
}

fn weighted_length([x, y, z]: [Rat; 3], [p, q, r]: [Rat; 3]) -> Rat {
    x * p + y * q + z * r
}

fn ratio(exponent: [Rat; 3], arms: [Rat; 3], price: Rat) -> Rat {
    weighted_length(exponent, wire_lengths(arms)) / price
}

fn omega([x, y, z]: [Rat; 3]) -> Rat {
    square(x * y + y * z + z * x) / (FOUR * x * y * z)
}

fn volume_law([x, y, z]: [Rat; 3]) -> Rat {
    Rat::new(3, 4) * (x + y + z)
}

fn exponents([a, b, c]: [Rat; 3]) -> [Rat; 3] {
    [
        TWO * a * b / (a + b),
        TWO * b * c / (b + c),
        TWO * c * a / (c + a),
    ]
}

fn reciprocal_arm_values([x, y, z]: [Rat; 3]) -> [Rat; 3] {
    let [u, v, w] = [x.inv(), y.inv(), z.inv()];
    [u + w - v, u + v - w, v + w - u]
}

fn slacks([x, y, z]: [Rat; 3]) -> [Rat; 3] {
    let (xy, yz, zx) = (x * y, y * z, z * x);
    [xy + yz - zx, yz + zx - xy, zx + xy - yz]
}

fn check_pair(
    exponent @ [x, y, z]: [Rat; 3],
    arms @ [a, b, c]: [Rat; 3],
    price: Rat,
    bound: Rat,
) -> Result<(), String> {
    let [p, q, r] = wire_lengths(arms);
    let product = p * q * r;
    let pairs = a * b + b * c + c * a;
    let length = weighted_length(exponent, [p, q, r]);
    let [u, v, w] = slacks(exponent);
    let (au, bv, cw) = (a * u, b * v, c * w);
    let flat_slack = x * y - (x + y) * z;

    // The active gap is exactly the weighted sum of three squared arm differences.
    let active_gap = square(x * y + y * z + z * x) * product - FOUR * x * y * z * pairs * length;
    if active_gap != c * square(au - bv) + a * square(bv - cw) + b * square(cw - au) {
        return Err(format!(
            "active gap identity failed at {exponent:?}, {arms:?}"
        ));
    }

    // The flat gap has a strictly positive term even when the flat slack is zero.
    let flat_gap = (x + y) * ((x + y) * product - pairs * length);
    if flat_gap
        != square(a) * c * square(y)
            + a * square(c) * square(x)
            + b * square(a * y - c * x)
            + flat_slack * (a + c) * pairs
    {
        return Err(format!(
            "flat gap identity failed at {exponent:?}, {arms:?}"
        ));
    }

    // The active branch allows equality exactly on the optimum ray. The flat branch is strict.
    let got = length / price;
    let attains = flat_slack < Rat::ZERO && au == bv && bv == cw;
    if got > bound || (got == bound) != attains {
        return Err(format!(
            "tripod bound or equality failed at {exponent:?}, {arms:?}: ratio={got}, bound={bound}"
        ));
    }
    Ok(())
}

fn check_active_optimum(exponent @ [x, y, z]: [Rat; 3], bound: Rat) -> Result<[Rat; 3], String> {
    let [u, v, w] = slacks(exponent);
    let k = x * y * z;
    let s = x * y + y * z + z * x;

    // Positive reciprocal-slack arms attain the exponent on the whole active grid.
    if [u, v, w].iter().any(|&slack| slack <= Rat::ZERO) {
        return Err(format!(
            "active optimum needs positive slacks at {exponent:?}"
        ));
    }
    let arms = [k / u, k / v, k / w];
    if ratio(exponent, arms, dstar(arms)) != bound {
        return Err(format!(
            "active optimum failed to attain the bound at {exponent:?}"
        ));
    }

    // The normalised arms have price one and their pair sums are the optimal wire rates.
    let m = EIGHT * square(k);
    let normalised = [s * v * w / m, s * w * u / m, s * u * v / m];
    let rates = wire_lengths(normalised);
    let expected = [
        s * w / (FOUR * k * x),
        s * u / (FOUR * k * y),
        s * v / (FOUR * k * z),
    ];
    if dstar(normalised) != Rat::ONE || rates != expected {
        return Err(format!(
            "active normalisation or wire rates failed at {exponent:?}"
        ));
    }
    Ok(rates)
}

fn check_zero_arms(
    exponent @ [x, y, z]: [Rat; 3],
    arms @ [a, b, c]: [Rat; 3],
) -> Result<(), String> {
    let price = dstar(arms);
    let bound = x + y;
    let got = ratio(exponent, arms, price);

    // The price is the arm sum, and the gap is a sum weighted by the exponent differences.
    let gap = a * (y - z) + c * (x - z);
    if price != a + b + c || price * (bound - got) != gap || got > bound {
        return Err(format!("zero-arm bound failed at {exponent:?}, {arms:?}"));
    }

    // If the smallest exponent is strict, only the middle arm may survive at equality.
    if z < y && (got == bound) != (a == Rat::ZERO && c == Rat::ZERO && b > Rat::ZERO) {
        return Err(format!(
            "zero-arm equality failed at {exponent:?}, {arms:?}"
        ));
    }
    Ok(())
}

fn check_flat_ray(z: Rat) -> Result<Vec<(i128, Rat)>, String> {
    let one = Rat::ONE;
    let mut previous = Rat::ZERO;
    let mut values = Vec::new();
    for t in [1, 10, 100, 1000, 10000] {
        let b = Rat::from_int(t);
        let arms = [one, b, one];
        let got = ratio([one, one, z], arms, dstar(arms));

        // The flat ray increases below 2 and its rational formula tends to 2 as t grows.
        let expected = (TWO * b + one) * (TWO * (b + one) + TWO * z) / (TWO * square(b + one));
        if got != expected || got <= previous || got >= TWO {
            return Err(format!(
                "flat sharpness failed at z={z}, t={t}: ratio={got}"
            ));
        }
        previous = got;
        values.push((t, got));
    }
    Ok(values)
}

/// Check the tripod certificates, both branches, and their extremal examples over the rationals.
pub fn check_tripod() -> Result<TripodReport, String> {
    let grid = [
        Rat::new(1, 3),
        Rat::new(1, 2),
        Rat::new(2, 3),
        Rat::ONE,
        Rat::new(3, 2),
        Rat::from_int(2),
        Rat::from_int(3),
    ];
    let mut triples = Vec::new();
    for a in grid {
        for b in grid {
            for c in grid {
                let arms = [a, b, c];
                let pairs = a * b + b * c + c * a;
                let pair_sums = (a + b) * (b + c) * (c + a);
                let price = dstar(arms);

                // Clearing the harmonic term gives the closed tripod price.
                if price != pair_sums / pairs {
                    return Err(format!("tripod price identity failed at {arms:?}"));
                }

                // Each reciprocal triangle slack is the reciprocal of its positive arm.
                let exponent = exponents(arms);
                let recovered = reciprocal_arm_values(exponent);
                if recovered.iter().any(|&r| r <= Rat::ZERO)
                    || recovered != [a.inv(), b.inv(), c.inv()]
                {
                    return Err(format!("tripod arm recovery failed at {arms:?}"));
                }

                // The ratio on the recovered arms attains the rectangular exponent.
                let attained = ratio(exponent, arms, price);
                if attained != omega(exponent) || attained != TWO * square(pairs) / pair_sums {
                    return Err(format!("tripod attainment failed at {arms:?}"));
                }
                triples.push((arms, price));
            }
        }
    }

    let mut boundary = Vec::new();
    let mut nonnegative_grid = vec![Rat::ZERO];
    nonnegative_grid.extend(grid);
    for &a in &nonnegative_grid {
        for &b in &nonnegative_grid {
            for &c in &nonnegative_grid {
                let arms = [a, b, c];
                // The boundary has at least one missing arm and a nonzero total price.
                if arms.contains(&Rat::ZERO) && arms != [Rat::ZERO; 3] {
                    boundary.push(arms);
                }
            }
        }
    }

    let mut active_triples = 0;
    let mut flat_triples = 0;
    for &(mut exponent, _) in &triples {
        exponent.sort_unstable_by(|a, b| b.cmp(a));
        let [x, y, z] = exponent;

        // The rectangular formula equals the symmetric square and the volume plus penalty.
        let rectangular = x + y + square((x + y) * z - x * y) / (FOUR * x * y * z);
        let penalty =
            square(x) * square(y - z) + square(y) * square(z - x) + square(z) * square(x - y);
        let symmetric = omega(exponent);
        if rectangular != symmetric
            || symmetric != volume_law(exponent) + penalty / (EIGHT * x * y * z)
        {
            return Err(format!(
                "rectangular exponent identities failed at {exponent:?}"
            ));
        }

        // At and below the reciprocal-triangle threshold the sharp bound is x+y.
        let bound = if (x + y) * z > x * y {
            active_triples += 1;
            check_active_optimum(exponent, symmetric)?;
            symmetric
        } else {
            flat_triples += 1;
            x + y
        };
        for &(arms, price) in &triples {
            check_pair(exponent, arms, price, bound)?;
        }
        for &arms in &boundary {
            check_zero_arms(exponent, arms)?;
        }
    }

    let mut wire_rates = Vec::new();
    for (z, first, third) in [
        (Rat::ONE, Rat::new(3, 4), Rat::new(3, 4)),
        (Rat::new(3, 4), Rat::new(5, 6), Rat::new(5, 9)),
        (Rat::new(2, 3), Rat::new(7, 8), Rat::new(7, 16)),
        (Rat::new(3, 5), Rat::new(11, 12), Rat::new(11, 36)),
        (Rat::new(11, 20), Rat::new(21, 22), Rat::new(21, 121)),
    ] {
        let exponent = [Rat::ONE, Rat::ONE, z];
        let rates = check_active_optimum(exponent, omega(exponent))?;

        // For a square base the first two wires agree and the third shrinks toward zero.
        let s = Rat::ONE + TWO * z;
        let formula = [
            s / (FOUR * z),
            s / (FOUR * z),
            s * (TWO * z - Rat::ONE) / (FOUR * square(z)),
        ];
        if rates != formula || rates != [first, first, third] {
            return Err(format!("square-base wire rates failed at z={z}"));
        }
        wire_rates.push((z, rates));
    }

    let flat_ratios = check_flat_ray(Rat::new(1, 3))?;

    // The flat certificate bounds every positive tripod by 2 here, and the flat ray tends to 2.
    // Zero arms also give at most 2, so the unclipped exponent overestimates by at least 1/4.
    let control_z = Rat::new(1, 4);
    let unclipped = omega([Rat::ONE, Rat::ONE, control_z]);
    if TWO * control_z > Rat::ONE || unclipped - TWO != Rat::new(1, 4) {
        return Err(
            "unclipped exponent control: expected the flat bound to be smaller by 1/4".into(),
        );
    }
    check_flat_ray(control_z)?;

    let arms = [Rat::ONE, Rat::ONE, Rat::from_int(2)];
    let exponent @ [x, y, z] = exponents(arms);
    let attainable = ratio(exponent, arms, dstar(arms));

    // Off the diagonal an attainable value exceeds the volume law.
    let volume = volume_law(exponent);
    if attainable <= volume {
        return Err("volume law control: expected an attainable value above the volume law".into());
    }

    // Adding all three reciprocal exponents gives the wrong reciprocal arm.
    let wrong = x.inv() + y.inv() + z.inv();
    let correct = arms[0].inv();
    if wrong == correct {
        return Err("wrong arm control: expected the all-plus formula to fail".into());
    }

    Ok(TripodReport {
        arm_triples: triples.len(),
        active_triples,
        flat_triples,
        wire_rates,
        flat_ratios,
        unclipped_witness: (unclipped, TWO),
        volume_law_witness: (volume, attainable),
        wrong_arm_witness: (correct, wrong),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    // Run both certificates and all extremal checks over the full grids.
    #[test]
    fn exact_tripod_identities_grid_and_controls() {
        let report = check_tripod().expect("tripod check failed");
        assert_eq!(report.arm_triples, 343);
        assert_eq!(report.active_triples + report.flat_triples, 343);
        assert!(report.active_triples > 0 && report.flat_triples > 0);
        assert_eq!(report.wire_rates.len(), 5);
        assert_eq!(report.flat_ratios.len(), 5);
        assert_eq!(report.unclipped_witness, (Rat::new(9, 4), TWO));
        assert!(report.volume_law_witness.0 < report.volume_law_witness.1);
        assert_ne!(report.wrong_arm_witness.0, report.wrong_arm_witness.1);
    }

    // At the threshold positive arms are strict and the single middle arm attains the flat bound.
    #[test]
    fn tripod_flat_threshold_and_zero_arm_equality() {
        let exponent = [Rat::ONE, Rat::ONE, Rat::new(1, 2)];
        let positive = [Rat::ONE; 3];
        check_pair(exponent, positive, dstar(positive), TWO).unwrap();
        let middle_only = [Rat::ZERO, Rat::ONE, Rat::ZERO];
        check_zero_arms(exponent, middle_only).unwrap();
        assert_eq!(ratio(exponent, middle_only, dstar(middle_only)), TWO);
    }
}

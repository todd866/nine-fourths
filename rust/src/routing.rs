//! Routing individual matrix entries to additive addresses.

use std::collections::HashMap;

use crate::rng::SplitMix64;
use crate::support::{legal, triples, Triad};

type Address = Vec<usize>;
type Table = Vec<Vec<Address>>;

struct Group(Vec<usize>);

impl Group {
    fn add(&self, a: &[usize], b: &[usize]) -> Address {
        self.0
            .iter()
            .zip(a.iter().zip(b))
            .map(|(&m, (&a, &b))| (a + b) % m)
            .collect()
    }

    fn sub(&self, a: &[usize], b: &[usize]) -> Address {
        self.0
            .iter()
            .zip(a.iter().zip(b))
            .map(|(&m, (&a, &b))| (a + m - b) % m)
            .collect()
    }

    fn zero(&self) -> Address {
        vec![0; self.0.len()]
    }

    fn sum_is_zero(&self, a: &[usize], b: &[usize], c: &[usize]) -> bool {
        self.0
            .iter()
            .enumerate()
            .all(|(i, &m)| (a[i] + b[i] + c[i]) % m == 0)
    }

    fn random(&self, rng: &mut SplitMix64) -> Address {
        self.0.iter().map(|&m| rng.gen_range_usize(m)).collect()
    }
}

struct Differences {
    alpha: Vec<Address>,
    beta: Vec<Address>,
    gamma: Vec<Address>,
}

impl Differences {
    fn assignment(&self, g: &Group) -> Assignment {
        let n = self.alpha.len();
        Assignment {
            p: table(n, |i, j| g.sub(&self.alpha[i], &self.beta[j])),
            q: table(n, |j, k| g.sub(&self.beta[j], &self.gamma[k])),
            r: table(n, |k, i| g.sub(&self.gamma[k], &self.alpha[i])),
        }
    }

    fn spurious_triad(&self, g: &Group) -> Option<Triad> {
        let mut seen = HashMap::new();
        for (i, j, k) in triples(self.alpha.len()) {
            let sum = g.add(&g.add(&self.alpha[i], &self.beta[j]), &self.gamma[k]);
            if let Some((ip, jp, kp)) = seen.insert(sum, (i, j, k)) {
                return Some([(i, jp), (j, kp), (k, ip)]);
            }
        }
        None
    }
}

struct Assignment {
    p: Table,
    q: Table,
    r: Table,
}

impl Assignment {
    fn sum_is_zero(&self, g: &Group, [(i, jp), (j, kp), (k, ip)]: Triad) -> bool {
        g.sum_is_zero(&self.p[i][jp], &self.q[j][kp], &self.r[k][ip])
    }

    fn recover(&self, g: &Group, k0: usize) -> Differences {
        let alpha = self.r[k0].iter().map(|r| g.sub(&g.zero(), r)).collect();
        let beta: Vec<_> = self.q.iter().map(|q| q[k0].clone()).collect();
        let gamma = self.q[0].iter().map(|q| g.sub(&beta[0], q)).collect();
        Differences { alpha, beta, gamma }
    }
}

fn table(n: usize, mut f: impl FnMut(usize, usize) -> Address) -> Table {
    (0..n).map(|i| (0..n).map(|j| f(i, j)).collect()).collect()
}

/// Sample entries in three anchor slices directly and complete them by triangle sums.
/// The fixed row and column used here are independent of the recovery anchors.
fn random_legal_assignment(n: usize, g: &Group, rng: &mut SplitMix64) -> Assignment {
    let anchor = n - 1;
    let p_row: Vec<_> = (0..n).map(|_| g.random(rng)).collect();
    let r_col: Vec<_> = (0..n).map(|_| g.random(rng)).collect();
    let r_row: Vec<_> = (0..n)
        .map(|i| {
            if i == anchor {
                r_col[anchor].clone()
            } else {
                g.random(rng)
            }
        })
        .collect();
    let missing = |a: &[usize], b: &[usize]| g.sub(&g.zero(), &g.add(a, b));
    let q = table(n, |j, k| missing(&p_row[j], &r_col[k]));
    let r = table(n, |k, i| {
        let p_anchor = missing(&r_row[i], &q[anchor][anchor]);
        missing(&p_anchor, &q[anchor][k])
    });
    let p = table(n, |i, j| missing(&q[j][anchor], &r[anchor][i]));
    Assignment { p, q, r }
}

fn scan(
    n: usize,
    g: &Group,
    assignment: &Assignment,
    certificate: Option<Triad>,
) -> Result<usize, String> {
    let mut count = 0;
    let mut found = false;
    for (i, j, k) in triples(n) {
        for (ip, jp, kp) in triples(n) {
            let triad = [(i, jp), (j, kp), (k, ip)];
            let zero = assignment.sum_is_zero(g, triad);
            let is_legal = legal(triad);
            if (is_legal && !zero) || (certificate.is_none() && !is_legal && zero) {
                return Err(format!("n={n}, group {:?}: wrong sum at {triad:?}", g.0));
            }
            found |= certificate == Some(triad) && zero && !is_legal;
            count += 1;
        }
    }
    if let Some(triad) = certificate {
        if !found {
            return Err(format!(
                "n={n}, group {:?}: invalid certificate {triad:?}",
                g.0
            ));
        }
    }
    Ok(count)
}

pub struct RoutingReport {
    pub sharp_sextuples: usize,
    pub undersized_trials: usize,
    pub recovery_trials: usize,
}

pub fn check_routing(n: usize) -> Result<RoutingReport, String> {
    let g = Group(vec![n; 3]);
    let axes = Differences {
        alpha: (0..n).map(|i| vec![i, 0, 0]).collect(),
        beta: (0..n).map(|j| vec![0, j, 0]).collect(),
        gamma: (0..n).map(|k| vec![0, 0, k]).collect(),
    };
    let sharp_sextuples = scan(n, &g, &axes.assignment(&g), None)?;
    if axes.spurious_triad(&g).is_some() {
        return Err(format!(
            "n={n}: the sharp example produced a spurious triad"
        ));
    }

    let mut rng = SplitMix64::new(0x9_4000 + n as u64);
    let trials = 200;
    for trial in 0..trials {
        let bound = n.pow(3) - 1;
        let undersized = if trial % 2 == 0 {
            Group(vec![2 + rng.gen_range_usize(bound / 2 - 1), 2])
        } else {
            Group(vec![2 + rng.gen_range_usize(bound - 1)])
        };
        let mut sample = || (0..n).map(|_| undersized.random(&mut rng)).collect();
        let differences = Differences {
            alpha: sample(),
            beta: sample(),
            gamma: sample(),
        };
        let certificate = differences.spurious_triad(&undersized).ok_or_else(|| {
            format!(
                "n={n}, group {:?}: missing spurious triad at trial {trial}",
                undersized.0
            )
        })?;
        scan(
            n,
            &undersized,
            &differences.assignment(&undersized),
            Some(certificate),
        )?;

        let assignment = random_legal_assignment(n, &g, &mut rng);
        for (i, j, k) in triples(n) {
            if !assignment.sum_is_zero(&g, [(i, j), (j, k), (k, i)]) {
                return Err(format!(
                    "n={n}, trial {trial}: a generated legal triangle did not close"
                ));
            }
        }
        let recovered = assignment
            .recover(&g, rng.gen_range_usize(n))
            .assignment(&g);
        if recovered.p != assignment.p || recovered.q != assignment.q || recovered.r != assignment.r
        {
            return Err(format!(
                "n={n}, trial {trial}: recovered differences do not match"
            ));
        }
    }
    Ok(RoutingReport {
        sharp_sextuples,
        undersized_trials: trials,
        recovery_trials: trials,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sharp_addresses_and_undersized_collisions() {
        for n in 2usize..=4 {
            let report = check_routing(n).unwrap();
            assert_eq!(report.sharp_sextuples, n.pow(6));
            assert_eq!(report.undersized_trials, 200);
            assert_eq!(report.recovery_trials, 200);
        }
    }
}

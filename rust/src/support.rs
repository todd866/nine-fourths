//! Nonnegative rank-one terms are supported on boxes of tensor coordinates.

pub(crate) type Entry = (usize, usize);
pub(crate) type Triad = [Entry; 3];

pub(crate) fn legal([a, b, c]: Triad) -> bool {
    a.1 == b.0 && b.1 == c.0 && c.1 == a.0
}

pub(crate) fn triples(n: usize) -> impl Iterator<Item = (usize, usize, usize)> {
    (0..n).flat_map(move |i| (0..n).flat_map(move |j| (0..n).map(move |k| (i, j, k))))
}

fn coordinates(mask: u8) -> impl Iterator<Item = Entry> {
    (0..4)
        .filter(move |&x| mask & (1 << x) != 0)
        .map(|x| (x / 2, x % 2))
}

pub fn check_boxes_at_two() -> Result<(usize, usize), String> {
    let mut checked = 0;
    let mut legal_boxes = 0;
    for a in 1u8..16 {
        for b in 1u8..16 {
            for c in 1u8..16 {
                checked += 1;
                if coordinates(a)
                    .all(|a| coordinates(b).all(|b| coordinates(c).all(|c| legal([a, b, c]))))
                {
                    if !(a.is_power_of_two() && b.is_power_of_two() && c.is_power_of_two()) {
                        return Err(format!(
                            "n=2: nonsingleton legal box {a:#b}, {b:#b}, {c:#b}"
                        ));
                    }
                    legal_boxes += 1;
                }
            }
        }
    }
    if legal_boxes != 8 {
        return Err(format!("n=2: found {legal_boxes} legal boxes, expected 8"));
    }
    Ok((checked, legal_boxes))
}

pub fn check_pairs(n: usize) -> Result<usize, String> {
    let support: Vec<_> = triples(n)
        .map(|(i, j, k)| [(i, j), (j, k), (k, i)])
        .collect();
    let mut pairs = 0;
    for (offset, &[a, b, c]) in support.iter().enumerate() {
        for &[a2, b2, c2] in &support[offset + 1..] {
            let has_illegal = [a, a2].into_iter().any(|a| {
                [b, b2]
                    .into_iter()
                    .any(|b| [c, c2].into_iter().any(|c| !legal([a, b, c])))
            });
            if !has_illegal {
                return Err(format!(
                    "n={n}: box spanned by {:?} and {:?} was legal",
                    [a, b, c],
                    [a2, b2, c2]
                ));
            }
            pairs += 1;
        }
    }
    Ok(pairs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn support_boxes_are_singletons() {
        assert_eq!(check_boxes_at_two().unwrap(), (3375, 8));
        for n in 2..=6 {
            let size = n * n * n;
            assert_eq!(check_pairs(n).unwrap(), size * (size - 1) / 2);
        }
    }
}

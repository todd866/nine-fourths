//! Exhaustive census of one-rule binary semi-Thue systems `u -> v`
//! with `1 <= |u| <= 3` and `0 <= |v| <= 3` (210 systems total:
//! 14 erasing + 196 non-erasing; 12 unary-0 + 12 unary-1 + 186 mixed).
//!
//! For each rule we compute:
//!   1. Unrestricted dependency poset on strings of length <= 8 with >= 2 linear extensions:
//!      always YES (210/210) via `u ++ u -> v ++ u -> v ++ v`.
//!   2. Complete (normal-form) reduction dependency poset on strings of length <= 8 with
//!      >= 2 linear extensions (all intermediate strings <= 8): YES iff `u` is not a
//!      substring of `v` (162 YES, 48 NO).
//!   3. Connected non-chain dependency poset on strings of length <= 8 (all intermediate
//!      strings <= 8):
//!      - 3-event V-fork or Lambda-join: exact 72 YES / 138 NO (Lean-certified and
//!        algebraically proved for all string lengths in `SemiThueCensus.lean`).
//!      - 4-5 event connected non-chains: bounded BFS up to `max_steps = 5` finds 0
//!        additional witnesses among the remaining 138 rules (computational check only).
//!   4. Combinatorial self-overlap of LHS `u` (no non-empty proper border: 120/210
//!      self-overlap-free; Wolfram 2020 §5.5 p. 221 cites non-overlapping LHSs as
//!      eliminating critical overlaps, though causal-graph invariance is not proved here).
//!
//! Run with `--lean-certs` to print Lean certificate tables, or default for summary + table.

use std::collections::{HashSet, VecDeque};

type Word = Vec<u8>;

fn all_words(min_len: usize, max_len: usize) -> Vec<Word> {
    let mut out = Vec::new();
    for len in min_len..=max_len {
        for mask in 0..(1usize << len) {
            let mut w = Vec::with_capacity(len);
            for i in (0..len).rev() {
                w.push(((mask >> i) & 1) as u8);
            }
            out.push(w);
        }
    }
    out
}

fn contains_subword(w: &[u8], sub: &[u8]) -> bool {
    if sub.is_empty() {
        return true;
    }
    if sub.len() > w.len() {
        return false;
    }
    w.windows(sub.len()).any(|win| win == sub)
}

fn has_self_overlap(u: &[u8]) -> bool {
    for k in 1..u.len() {
        if u[k..] == u[..u.len() - k] {
            return true;
        }
    }
    false
}

fn fmt_word(w: &[u8]) -> String {
    if w.is_empty() {
        "ε".to_string()
    } else {
        w.iter().map(|b| if *b == 0 { '0' } else { '1' }).collect()
    }
}

fn fmt_lean_word(w: &[u8]) -> String {
    let elems: Vec<&str> = w.iter().map(|b| if *b == 0 { "false" } else { "true" }).collect();
    format!("[{}]", elems.join(", "))
}

/// Find a shortest sequence of step positions taking `start` (after applying `u -> v`
/// at pos 0 and pos |v| of `u ++ u`, yielding `v ++ v`) to a normal form, keeping every
/// intermediate string of length <= `max_len`.
fn find_nf_suffix(u: &[u8], v: &[u8], start: &Word, max_len: usize) -> Option<Vec<usize>> {
    if !contains_subword(start, u) {
        return Some(Vec::new());
    }
    let mut visited: HashSet<Word> = HashSet::new();
    let mut q: VecDeque<(Word, Vec<usize>)> = VecDeque::new();
    visited.insert(start.clone());
    q.push_back((start.clone(), Vec::new()));
    while let Some((w, path)) = q.pop_front() {
        if w.len() < u.len() {
            continue;
        }
        for i in 0..=(w.len() - u.len()) {
            if &w[i..i + u.len()] == u {
                let mut nw = Vec::with_capacity(w.len() - u.len() + v.len());
                nw.extend_from_slice(&w[..i]);
                nw.extend_from_slice(v);
                nw.extend_from_slice(&w[i + u.len()..]);
                if nw.len() <= max_len && visited.insert(nw.clone()) {
                    let mut npath = path.clone();
                    npath.push(i);
                    if !contains_subword(&nw, u) {
                        return Some(npath);
                    }
                    q.push_back((nw, npath));
                }
            }
        }
    }
    None
}

/// Check if a causal DAG given by `parents[e]` (list of parent event indices < e)
/// has a connected component containing two incomparable events (i.e. a connected
/// dependency poset with >= 2 linear extensions).
fn connected_nonchain_pair(parents: &[Vec<usize>]) -> Option<(usize, usize)> {
    let n = parents.len();
    if n < 3 {
        return None;
    }
    let mut anc = vec![0u64; n];
    let mut adj = vec![0u64; n];
    for e in 0..n {
        let mut a = 0u64;
        for &p in &parents[e] {
            a |= (1u64 << p) | anc[p];
            adj[e] |= 1u64 << p;
            adj[p] |= 1u64 << e;
        }
        anc[e] = a;
    }
    let mut seen = 0u64;
    for start in 0..n {
        if (seen & (1u64 << start)) != 0 {
            continue;
        }
        let mut comp = 0u64;
        let mut stack = vec![start];
        while let Some(x) = stack.pop() {
            if (comp & (1u64 << x)) != 0 {
                continue;
            }
            comp |= 1u64 << x;
            for y in 0..n {
                if (adj[x] & (1u64 << y)) != 0 && (comp & (1u64 << y)) == 0 {
                    stack.push(y);
                }
            }
        }
        seen |= comp;
        let nodes: Vec<usize> = (0..n).filter(|&i| (comp & (1u64 << i)) != 0).collect();
        if nodes.len() >= 3 {
            for idx_a in 0..nodes.len() {
                let a = nodes[idx_a];
                for &b in &nodes[(idx_a + 1)..] {
                    if (anc[b] & (1u64 << a)) == 0 && (anc[a] & (1u64 << b)) == 0 {
                        return Some((a, b));
                    }
                }
            }
        }
    }
    None
}

/// Exact search for a connected non-chain dependency poset on strings of length <= `max_len`
/// up to `max_steps` events. Because any connected non-chain has a minimal fork or join,
/// we search shortest traces via BFS over token-producer states (compressed by producer
/// equivalence class so distinct producer ids only matter modulo order of first appearance).
fn find_connected_nonchain(
    u: &[u8],
    v: &[u8],
    max_len: usize,
    max_steps: usize,
) -> Option<(Word, Vec<usize>)> {
    let lu = u.len();
    let lv = v.len();

    // Fast path: check all 3-event witnesses first (covers almost all YES rules instantaneously).
    for step_cap in [3usize, max_steps] {
        for init_len in lu..=max_len {
            for mask in 0..(1usize << init_len) {
                let mut w = Vec::with_capacity(init_len);
                for i in (0..init_len).rev() {
                    w.push(((mask >> i) & 1) as u8);
                }
                let init_state: Vec<(u8, i8)> = w.iter().map(|&c| (c, -1i8)).collect();
                let mut q: VecDeque<(Vec<(u8, i8)>, Vec<usize>, Vec<Vec<usize>>)> = VecDeque::new();
                let mut seen: HashSet<(Vec<u8>, Vec<i8>, Vec<Vec<usize>>)> = HashSet::new();
                seen.insert((w.clone(), vec![-1i8; init_len], Vec::new()));
                q.push_back((init_state, Vec::new(), Vec::new()));

                while let Some((state, positions, parents)) = q.pop_front() {
                    if parents.len() >= step_cap || state.len() < lu {
                        continue;
                    }
                    let e = parents.len();
                    for i in 0..=(state.len() - lu) {
                        if (0..lu).all(|k| state[i + k].0 == u[k]) {
                            let mut ps: Vec<usize> = Vec::new();
                            for k in 0..lu {
                                let p = state[i + k].1;
                                if p >= 0 {
                                    let pu = p as usize;
                                    if !ps.contains(&pu) {
                                        ps.push(pu);
                                    }
                                }
                            }
                            ps.sort_unstable();
                            let new_len = state.len() - lu + lv;
                            if new_len > max_len {
                                continue;
                            }
                            let mut npos = positions.clone();
                            npos.push(i);
                            let mut nparents = parents.clone();
                            nparents.push(ps);
                            if nparents.len() >= 3 && connected_nonchain_pair(&nparents).is_some() {
                                return Some((w, npos));
                            }
                            if nparents.len() < step_cap {
                                let mut nstate = Vec::with_capacity(new_len);
                                nstate.extend_from_slice(&state[..i]);
                                for &ch in v {
                                    nstate.push((ch, e as i8));
                                }
                                nstate.extend_from_slice(&state[i + lu..]);

                                let key_w: Vec<u8> = nstate.iter().map(|x| x.0).collect();
                                let key_p: Vec<i8> = nstate.iter().map(|x| x.1).collect();
                                if seen.insert((key_w, key_p, nparents.clone())) {
                                    q.push_back((nstate, npos, nparents));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

#[derive(Debug, Clone)]
struct RuleResult {
    u: Word,
    v: Word,
    self_overlap: bool,
    u_in_v: bool,
    complete_positions: Option<Vec<usize>>, // full positions starting from u ++ u
    connected_witness: Option<(Word, Vec<usize>)>,
}

fn run_census() -> Vec<RuleResult> {
    let lhs_words = all_words(1, 3);
    let rhs_words = all_words(0, 3);
    let mut results = Vec::with_capacity(lhs_words.len() * rhs_words.len());

    for u in &lhs_words {
        for v in &rhs_words {
            let u_in_v = contains_subword(v, u);
            let complete_positions = if u_in_v {
                None
            } else {
                let mut vv = v.clone();
                vv.extend_from_slice(v);
                find_nf_suffix(u, v, &vv, 8).map(|suffix| {
                    let mut full = vec![0usize, v.len()];
                    full.extend(suffix);
                    full
                })
            };
            let connected_witness = find_connected_nonchain(u, v, 8, 5);
            results.push(RuleResult {
                u: u.clone(),
                v: v.clone(),
                self_overlap: has_self_overlap(u),
                u_in_v,
                complete_positions,
                connected_witness,
            });
        }
    }
    results
}

fn main() {
    let lean_certs = std::env::args().any(|a| a == "--lean-certs");
    let results = run_census();

    let total = results.len();
    let non_erasing = results.iter().filter(|r| !r.v.is_empty()).count();
    let complete_yes = results.iter().filter(|r| r.complete_positions.is_some()).count();
    let complete_no = results.iter().filter(|r| r.complete_positions.is_none()).count();
    let u_in_v_count = results.iter().filter(|r| r.u_in_v).count();
    let conn_yes = results.iter().filter(|r| r.connected_witness.is_some()).count();
    let conn_yes_ne = results
        .iter()
        .filter(|r| !r.v.is_empty() && r.connected_witness.is_some())
        .count();
    let non_overlap = results.iter().filter(|r| !r.self_overlap).count();

    // Assert exact complete-reduction dichotomy: complete_yes iff !u_in_v
    assert_eq!(complete_no, u_in_v_count);
    for r in &results {
        assert_eq!(r.complete_positions.is_none(), r.u_in_v);
    }

    if lean_certs {
        println!("-- Complete-reduction certificates (162 rules where ¬IsInfix u v)");
        println!("def completeCerts : List (List Bool × List Bool × List Nat) := [");
        for r in &results {
            if let Some(pos) = &r.complete_positions {
                let ps: Vec<String> = pos.iter().map(|x| x.to_string()).collect();
                println!(
                    "  ({}, {}, [{}]),",
                    fmt_lean_word(&r.u),
                    fmt_lean_word(&r.v),
                    ps.join(", ")
                );
            }
        }
        println!("]");
        println!();
        println!("-- Connected non-chain certificates ({} rules)", conn_yes);
        println!("def connectedCerts : List (List Bool × List Bool × List Bool × List Nat) := [");
        for r in &results {
            if let Some((w, pos)) = &r.connected_witness {
                let ps: Vec<String> = pos.iter().map(|x| x.to_string()).collect();
                println!(
                    "  ({}, {}, {}, [{}]),",
                    fmt_lean_word(&r.u),
                    fmt_lean_word(&r.v),
                    fmt_lean_word(w),
                    ps.join(", ")
                );
            }
        }
        println!("]");
        return;
    }

    println!("One-rule binary semi-Thue census (1 <= |u| <= 3, 0 <= |v| <= 3, max string len <= 8)");
    println!("  Total systems:                         {}", total);
    println!("  Non-erasing (1 <= |v| <= 3):           {}", non_erasing);
    println!("  Self-overlap-free LHS (combinatorial): {}", non_overlap);
    println!("  Unrestricted >=2 linext:               {}/{}", total, total);
    println!(
        "  Complete-reduction >=2 linext:         {}/{} (NO = {} = exact u-in-v count)",
        complete_yes, total, complete_no
    );
    println!(
        "  Connected non-chain (3-ev / <=5-ev):   {}/{} (non-erasing: {}/{})",
        conn_yes, total, conn_yes_ne, non_erasing
    );
    println!();

    // Breakdown by (|u|, |v|)
    println!("Breakdown by (|u|, |v|):");
    println!("| |u| | |v| | Total | Unrestricted >=2 | Complete >=2 | u in v (No NF) | Connected >=2 |");
    println!("|-----|-----|-------|------------------|--------------|----------------|---------------|");
    for lu in 1..=3 {
        for lv in 0..=3 {
            let sub: Vec<&RuleResult> = results
                .iter()
                .filter(|r| r.u.len() == lu && r.v.len() == lv)
                .collect();
            let tot = sub.len();
            let comp = sub.iter().filter(|r| r.complete_positions.is_some()).count();
            let inv = sub.iter().filter(|r| r.u_in_v).count();
            let conn = sub.iter().filter(|r| r.connected_witness.is_some()).count();
            println!(
                "|  {}  |  {}  |  {:>3}  |       {:>3}        |     {:>3}      |      {:>3}       |      {:>3}      |",
                lu, lv, tot, tot, comp, inv, conn
            );
        }
    }

    // Also print breakdown by alphabet size (unary {0} vs unary {1} vs truly binary)
    let is_unary0: fn(&RuleResult) -> bool = |r| r.u.iter().chain(r.v.iter()).all(|&b| b == 0);
    let is_unary1: fn(&RuleResult) -> bool = |r| r.u.iter().chain(r.v.iter()).all(|&b| b == 1);
    let is_both: fn(&RuleResult) -> bool = |r| {
        let mut h0 = false;
        let mut h1 = false;
        for &b in r.u.iter().chain(r.v.iter()) {
            if b == 0 { h0 = true; } else { h1 = true; }
        }
        h0 && h1
    };
    println!();
    println!("Breakdown by active alphabet:");
    let groups: [(&str, fn(&RuleResult) -> bool); 3] = [
        ("Unary {0} only", is_unary0),
        ("Unary {1} only", is_unary1),
        ("Uses both {0,1}", is_both),
    ];
    for (label, pred) in groups {
        let sub: Vec<&RuleResult> = results.iter().filter(|r| pred(r)).collect();
        let tot = sub.len();
        let comp = sub.iter().filter(|r| r.complete_positions.is_some()).count();
        let conn = sub.iter().filter(|r| r.connected_witness.is_some()).count();
        println!(
            "  {:<18}: total={:>3}, unrestricted={:>3}, complete={:>3}, connected={:>3}",
            label, tot, tot, comp, conn
        );
    }

    // Print connected witness step-length distribution
    let mut max_conn_steps = 0usize;
    for r in &results {
        if let Some((_, pos)) = &r.connected_witness {
            if pos.len() > max_conn_steps {
                max_conn_steps = pos.len();
            }
        }
    }
    println!();
    println!("Max steps among connected witnesses: {}", max_conn_steps);
    for r in &results {
        if let Some((w, pos)) = &r.connected_witness {
            if pos.len() >= 4 {
                println!(
                    "  4+-step connected witness: {} -> {} on {} steps={:?}",
                    fmt_word(&r.u),
                    fmt_word(&r.v),
                    fmt_word(w),
                    pos
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn census_exact_counts_and_dichotomy() {
        let res = run_census();
        assert_eq!(res.len(), 210);
        let comp_yes = res.iter().filter(|r| r.complete_positions.is_some()).count();
        let u_in_v = res.iter().filter(|r| r.u_in_v).count();
        let conn_yes = res.iter().filter(|r| r.connected_witness.is_some()).count();
        let non_overlap = res.iter().filter(|r| !r.self_overlap).count();
        let unary0 = res
            .iter()
            .filter(|r| r.u.iter().chain(r.v.iter()).all(|&b| b == 0))
            .count();
        let unary1 = res
            .iter()
            .filter(|r| r.u.iter().chain(r.v.iter()).all(|&b| b == 1))
            .count();
        assert_eq!(comp_yes, 162);
        assert_eq!(u_in_v, 48);
        assert_eq!(conn_yes, 72);
        assert_eq!(non_overlap, 120);
        assert_eq!((unary0, unary1, res.len() - unary0 - unary1), (12, 12, 186));
        for r in &res {
            assert_eq!(r.complete_positions.is_none(), r.u_in_v);
            // Verify every complete certificate actually executes to a normal form within len <= 8
            if let Some(steps) = &r.complete_positions {
                let mut w = r.u.clone();
                w.extend_from_slice(&r.u);
                assert!(w.len() <= 8);
                assert!(steps.len() >= 2);
                assert_eq!(steps[0], 0);
                assert_eq!(steps[1], r.v.len());
                for &pos in steps {
                    assert!(pos + r.u.len() <= w.len());
                    assert_eq!(&w[pos..pos + r.u.len()], r.u.as_slice());
                    let mut nw = Vec::new();
                    nw.extend_from_slice(&w[..pos]);
                    nw.extend_from_slice(&r.v);
                    nw.extend_from_slice(&w[pos + r.u.len()..]);
                    assert!(nw.len() <= 8);
                    w = nw;
                }
                assert!(!contains_subword(&w, &r.u));
            }
        }
    }
}

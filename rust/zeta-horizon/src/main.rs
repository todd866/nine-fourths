//! CLI runner printing exact exhaustive census results for Target A and Target B.

use zeta_horizon::horizon::exhaustive_horizon_search;
use zeta_horizon::hyperelliptic_f3::enumerate_f3_hyperelliptic_cohort;

fn main() {
    for (q, max_j) in [(2, 40), (3, 50), (5, 80)] {
        match exhaustive_horizon_search(q, max_j) {
            Ok(rep) => {
                println!(
                    "q={}: box={}, on_circle={}, off_circle={}, H(q)={}, H_trace(q)={}, extremal={:?}",
                    rep.q,
                    rep.box_count,
                    rep.on_circle_count,
                    rep.off_circle_count,
                    rep.horizon_full,
                    rep.horizon_trace_only,
                    rep.extremal_full
                );
            }
            Err(e) => {
                eprintln!("error for q={q}: {e}");
                std::process::exit(1);
            }
        }
    }

    match enumerate_f3_hyperelliptic_cohort() {
        Ok(rep) => {
            println!(
                "F3 deg-7: total={}, squarefree={}, cohort={}, mixed_fibres={:?}",
                rep.total_monic, rep.total_squarefree, rep.cohort_size, rep.mixed_fibres
            );
            for f in &rep.fibres {
                println!(
                    "  fibre {:?}: total={}, 9|a3={}, 9!|a3={}, N3={:?}, a3={:?}",
                    f.n1_n2, f.total, f.div9_count, f.ndiv9_count, f.distinct_n3, f.distinct_a3
                );
            }
        }
        Err(e) => {
            eprintln!("error in F3 enumeration: {e}");
            std::process::exit(1);
        }
    }
}

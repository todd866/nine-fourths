//! Deterministic two-player batch experience-weighted attraction learning.
//!
//! The state stores choice logits (intensity times attraction), with each
//! player's mean subtracted to remove the redundant additive direction.

mod ladder;
mod metatime;
mod model;
mod observe;
mod rng;
mod rps;

pub use ladder::{Ladder, Projected, Score};
pub use metatime::{
    InternalProjected, MetatimeObservation, MetatimePlayer, MetatimeRun, MetatimeSchedule,
    PropagateRequest, PropagateResult, WholeKnowledge, observe_metatime, propagate_unitary,
};
pub use model::{Game, Learning, Step};
pub use observe::{Exponent, Observation, Prediction, Regime, Run, observe, observe_ladder};
pub use rps::{RpsRun, RpsTrace, rps};

/// An invalid input or non-finite computation.
#[derive(Debug, Clone, Copy)]
pub struct Error(pub(crate) &'static str);

impl std::fmt::Display for Error {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(self.0)
    }
}

impl std::error::Error for Error {}

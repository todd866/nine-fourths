//! Exact rational and verified floating-point implementations of the merged Lean 4
//! game-theory specifications:
//!
//! - [`core`]: mixed strategies, best responses, 2×2 Nash equilibria, and zero-sum
//!   minimax values (`Games.Core`).
//! - [`replicator`]: discrete and continuous replicator dynamics, KL divergence to an
//!   interior ESS, and exact potential-game improving steps (`Games.Replicator`).
//! - [`rps`]: parametrized Rock–Paper–Scissors KL regime classification and trajectories
//!   (`Games.RockPaperScissors`).
//! - [`game_choice`]: exit-bounded extraction, enclosure gains, seasonal switching with
//!   transition costs, and single-season regime observation (`Unification.Engine.GameChoice`).
//!
//! Players throughout are individuals. Any physical, ecological, or social identification
//! beyond the formalized mathematics is a **CONJECTURE**; see the crate README.

#![deny(clippy::unwrap_used, clippy::expect_used)]

pub mod core;
pub mod error;
pub mod game_choice;
pub mod json;
pub mod rational;
pub mod replicator;
pub mod rps;

pub use error::{EstimatorError as Error, Result};
pub use rational::{Rational, RationalMatrix};

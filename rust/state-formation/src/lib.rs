//! Consumer-resource model of individual activity, extraction, and monument stock.

mod experiments;
mod model;
mod warning;

pub use experiments::{Cycle, Sweep, SweepRow, run_sweep};
pub use model::{Eigenvalue, Equilibrium, Model, Parameters, Stability, State};
pub use warning::{Detection, WarningRow, Warnings, run_warnings};

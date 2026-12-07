//! Typed error definitions for `games`.

use std::fmt;

/// Convenience result alias for all library operations.
pub type Result<T> = std::result::Result<T, EstimatorError>;

/// Errors returned by `games` routines.
#[derive(Debug, Clone, PartialEq)]
pub enum EstimatorError {
    /// Input slice or matrix is empty when at least one element or row is required.
    EmptyInput(&'static str),
    /// Dimensions of matrices, vectors, or indices are incompatible.
    DimensionMismatch(String),
    /// A parameter or argument violates domain preconditions.
    InvalidInput(String),
    /// Input contains `NaN` or infinite floating-point values.
    NonFiniteInput(&'static str),
    /// Denominator vanished or matrix/distribution was degenerate where positivity is required.
    Degenerate(&'static str),
    /// Checked integer or rational arithmetic overflowed `i128`.
    ArithmeticOverflow(&'static str),
    /// Iterative numerical algorithm (such as Jacobi eigensolver) did not converge.
    ConvergenceFailure(String),
    /// JSON parsing or schema decoding failed.
    Json(String),
}

impl fmt::Display for EstimatorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyInput(ctx) => write!(f, "empty input: {ctx}"),
            Self::DimensionMismatch(msg) => write!(f, "dimension mismatch: {msg}"),
            Self::InvalidInput(msg) => write!(f, "invalid input: {msg}"),
            Self::NonFiniteInput(ctx) => write!(f, "non-finite floating-point value in {ctx}"),
            Self::Degenerate(ctx) => write!(f, "degenerate input: {ctx}"),
            Self::ArithmeticOverflow(ctx) => write!(f, "arithmetic overflow in {ctx}"),
            Self::ConvergenceFailure(msg) => write!(f, "convergence failure: {msg}"),
            Self::Json(msg) => write!(f, "JSON error: {msg}"),
        }
    }
}

impl std::error::Error for EstimatorError {}

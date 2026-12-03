import Mathlib

namespace Whole

theorem smoke_trace (A B : Matrix (Fin 2) (Fin 2) ℤ) : (A * B).trace = (B * A).trace :=
  Matrix.trace_mul_comm A B

end Whole

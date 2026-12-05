import OmegaBridge.GrainSqueeze
import OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard
import OAI.LinearAlgebra.MatrixExponent.Distinctness
import OAI.LinearAlgebra.MatrixExponent.Iteration
import OAI.LinearAlgebra.MatrixExponent.Rounds.Installation
import OAI.LinearAlgebra.SpectralBooks.SquareRankModel

namespace OmegaBridge

open Filter OAI.LinearAlgebra
open MatrixExponent SpectralBooks

/-- One compression step and the independent hardness bound on its output size.
The copy-count guard is the one used in the upstream iteration. -/
theorem compressed_list_is_squeeze {F : Type} [Field F] [Finite F]
    (shared : Prices.SharedPrice (AlgebraicClosure F)) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ η : ℝ, 0 < η →
      ∃ γ : ℝ, 0 < γ ∧ ∀ δ : ℝ, 0 < δ →
        ∀ᶠ w : ℕ in atTop, ∀ t m : ℕ, 1 ≤ t → Realizes F w t m →
          (m : ℝ) ≤ (listBits w : ℝ) ^ (21 / 20 : ℝ) →
          ∃ d m' : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (listBits w : ℝ) ^ δ ∧
            Realizes F w (t * d) m' ∧
            (t * d ≤ listBits w →
              let h : ℝ := Nat.clog 2 (listBits w)
              GrainSqueeze (m' : ℝ)
                ((↑(t * d) : ℝ) * listBits w * (w : ℝ) ^ σ / 3)
                (d * ((m : ℝ) * h ^ (-γ) + t * (listBits w : ℝ) * h ^ η))) := by
  obtain ⟨σ, hσ, hard⟩ := BatchDescent.manyList F
  refine ⟨σ, hσ, fun η hη => ?_⟩
  obtain ⟨γ, hγ, compress⟩ := (compresses_of_shared_price shared).lists η hη
  refine ⟨γ, hγ, fun δ hδ => ?_⟩
  filter_upwards [hard, compress δ hδ] with w floorAtWidth compressAtWidth
  intro t m ht realizes size
  obtain ⟨d, m', hd, hdBound, output, cap⟩ := compressAtWidth t m ht realizes size
  refine ⟨d, m', hd, hdBound, output, fun within => ⟨?_, cap⟩⟩
  exact ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).2
    (by simpa only [mul_comm (m' : ℝ) 3] using
      floorAtWidth (t * d) m' (Nat.mul_pos ht hd) within output)).le

/-- The all-field lower bound via the finite-field network obstruction. -/
theorem formalOmega_lower_bound_via_lists (F : Type*) [Field F] :
    (9 : ℝ) / 4 ≤ formalOmega F 1 1 1 := by
  rw [formalOmega_square_eq_omega]
  by_contra! saving
  obtain ⟨k, field, finite, small⟩ := finite_specialization saving
  let := field
  let := finite
  exact incompatible (seed k) (BatchDescent.manyList k) (compression_of_square_saving small)

/-- The finite-size rank squeeze for an exact division-free square circuit.
Its rank floor is a consequence of the lower bound via list distinctness. -/
theorem omega_lower_is_squeeze {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    {P : OAI.MatrixMultiplication.Arithmetic.MatrixAlgorithm F n n n}
    (correct : FormalCorrect P) :
    GrainSqueeze (tensorRank (matrixTensor F n n n) : ℝ)
      ((n : ℝ) ^ (9 / 4 : ℝ)) (2 * (multiplicationCount P.program : ℝ)) := by
  refine ⟨?_, ?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
      (formalOmega_lower_bound_via_lists F)).trans (rpow_formalOmega_le_tensorRank F hn)
  · exact_mod_cast matrixTensor_rank_le_twice_multiplicationCount correct

end OmegaBridge

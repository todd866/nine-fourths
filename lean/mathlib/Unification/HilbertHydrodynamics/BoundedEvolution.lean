import Mathlib.Analysis.ODE.ExistUnique

noncomputable section

namespace HilbertSpine.Harmonic

open Set Filter
open scoped Topology

/-- A globally bounded Lipschitz vector field has a global integral curve.

The proof glues the local Picard curves on intervals centred at zero.  The
boundedness hypothesis lets the Picard radius grow linearly with the interval,
so every finite interval is covered.
-/
theorem bounded_evolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v : E → E) (K L : NNReal)
    (hK : LipschitzWith K v) (hL : ∀ x, ‖v x‖ ≤ L) (u : E) :
    ∃ x : ℝ → E, x 0 = u ∧ ∀ t, HasDerivAt x (v (x t)) t := by
  have local_exists : ∀ n : ℕ, ∃ f : ℝ → E, f 0 = u ∧
      ∀ t ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ),
        HasDerivWithinAt f (v (f t)) (Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)) t := by
    intro n
    let A : NNReal := L * (n + 1)
    have hpic : IsPicardLindelof (fun _ : ℝ => v)
        (tmin := -(n + 1 : ℝ)) (tmax := (n + 1 : ℝ))
        ⟨0, by
          constructor
          · exact neg_nonpos.mpr (by positivity)
          · exact add_nonneg (Nat.cast_nonneg n) zero_le_one⟩ u A 0 L K := by
      apply IsPicardLindelof.of_time_independent
      · intro x hx
        exact hL x
      · exact hK.lipschitzOnWith
      · simp [A]
    obtain ⟨f, hf, hfd⟩ :=
      IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ hpic
    refine ⟨f, hf, ?_⟩
    simpa only [Pi.zero_apply] using hfd
  let curve : ℕ → ℝ → E := fun n => Classical.choose (local_exists n)
  have curve_spec (n : ℕ) :
      (curve n) 0 = u ∧
      ∀ t ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ),
        HasDerivWithinAt (curve n) (v (curve n t))
          (Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)) t := by
    exact Classical.choose_spec (local_exists n)
  have agree (m n : ℕ) :
      EqOn (curve m) (curve n)
        (Ioo (-(min m n : ℝ) - 1) ((min m n : ℝ) + 1)) := by
    apply ODE_solution_unique_of_mem_Ioo (s := fun _ : ℝ => univ)
      (v := fun _ : ℝ => v) (K := K) (a := -(min m n : ℝ) - 1)
      (b := (min m n : ℝ) + 1) (t₀ := (0 : ℝ))
    · intro t ht
      exact hK.lipschitzOnWith.mono (subset_univ _)
    · have hm : (0 : ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
      have hn : (0 : ℝ) ≤ n := by exact_mod_cast Nat.zero_le n
      have hmin : (0 : ℝ) ≤ min (m : ℝ) n := le_min hm hn
      constructor <;> linarith
    · intro t ht
      have hmin : (min m n : ℝ) ≤ m := by exact_mod_cast Nat.min_le_left m n
      have hm : t ∈ Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ) := by
        constructor <;> linarith [ht.1, ht.2, hmin]
      refine ⟨(curve_spec m).2 t ⟨le_of_lt hm.1, le_of_lt hm.2⟩ |>.hasDerivAt
          (Icc_mem_nhds hm.1 hm.2), trivial⟩
    · intro t ht
      have hmin : (min m n : ℝ) ≤ n := by exact_mod_cast Nat.min_le_right m n
      have hn : t ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
        constructor <;> linarith [ht.1, ht.2, hmin]
      refine ⟨(curve_spec n).2 t ⟨le_of_lt hn.1, le_of_lt hn.2⟩ |>.hasDerivAt
          (Icc_mem_nhds hn.1 hn.2), trivial⟩
    · exact (curve_spec m).1.trans (curve_spec n).1.symm
  let x : ℝ → E := fun t => curve (Nat.ceil |t|) t
  refine ⟨x, ?_, ?_⟩
  · simpa [x] using (curve_spec 0).1
  · intro t
    let n := Nat.ceil |t|
    have ht : t ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ |t| := abs_nonneg t
      have hc : |t| ≤ (n : ℝ) := Nat.le_ceil _
      constructor <;> linarith [neg_abs_le t, le_abs_self t, hc]
    have hlocal : HasDerivAt (curve n) (v (curve n t)) t := by
      exact (curve_spec n).2 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩ |>.hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    have agree_at (m k : ℕ) (s : ℝ)
        (hm : s ∈ Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ))
        (hk : s ∈ Ioo (-(k + 1 : ℝ)) (k + 1 : ℝ)) :
        curve m s = curve k s := by
      apply agree m k
      by_cases h : m ≤ k
      · have hreal : (m : ℝ) ≤ k := by exact_mod_cast h
        have hh : min (m : ℝ) k = m := min_eq_left hreal
        constructor <;> linarith [hm.1, hm.2, hh]
      · have h' : k ≤ m := Nat.le_of_lt (Nat.lt_of_not_ge h)
        have hreal : (k : ℝ) ≤ m := by exact_mod_cast h'
        have hh : min (m : ℝ) k = k := min_eq_right hreal
        constructor <;> linarith [hk.1, hk.2, hh]
    have heq : x =ᶠ[𝓝 t] curve n := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hm0 : |s| ≤ (Nat.ceil |s| : ℝ) := Nat.le_ceil _
      have hm : s ∈ Ioo (-(Nat.ceil |s| + 1 : ℝ))
          (Nat.ceil |s| + 1 : ℝ) := by
        constructor <;> linarith [neg_abs_le s, le_abs_self s, hm0]
      exact agree_at (Nat.ceil |s|) n s hm hs
    have hx : HasDerivAt x (v (curve n t)) t :=
      hlocal.congr_of_eventuallyEq heq
    simpa [x] using hx

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.bounded_evolution

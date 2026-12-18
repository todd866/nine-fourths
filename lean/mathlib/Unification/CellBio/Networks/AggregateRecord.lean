module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Individual networks from population means

For at least two samples the mean and the corresponding leave-one-out mean
recover each individual exactly. This gives the linear core of sample-specific
network reconstruction. For two samples, squaring both means gives an
error of minus half the squared edge difference. A nonlinear estimator must
account for this discrepancy. For a positive sample count the families
with a given mean form an affine space. For finitely many edges its dimension
is the number of edges times the number of samples after the first. With
at least two samples and one edge, the mean alone cannot recover even one
named sample. Supplying all
leave-one-out means makes the observation injective.

**THESIS.** A population network is a record of many individuals. The
dimension of its fibre measures how many independent real coordinates it
leaves undetermined when the weights are unrestricted.
-/

public noncomputable section
namespace Unification.CellBio.Networks

open Finset

variable {N : ℕ} {E : Type*}

def agg (w : Fin N → E → ℝ) : E → ℝ :=
  (N : ℝ)⁻¹ • ∑ i, w i

def aggWithout (w : Fin N → E → ℝ) (q : Fin N) : E → ℝ :=
  ((N : ℝ) - 1)⁻¹ • ∑ i ∈ univ.erase q, w i

theorem recover (h : 2 ≤ N) (w : Fin N → E → ℝ) (q : Fin N) :
    (N : ℝ) • agg w - ((N : ℝ) - 1) • aggWithout w q = w q := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast h
  unfold agg aggWithout
  rw [smul_inv_smul₀ (by linarith : (N : ℝ) ≠ 0),
      smul_inv_smul₀ (by linarith : (N : ℝ) - 1 ≠ 0), sub_eq_iff_eq_add]
  exact (add_sum_erase univ w (mem_univ q)).symm

/-- Normalize by the mass of the retained samples. -/
def weighted (a : Fin N → ℝ) (w : Fin N → E → ℝ) (s : Finset (Fin N)) : E → ℝ :=
  (∑ i ∈ s, a i)⁻¹ • ∑ i ∈ s, a i • w i

theorem recover_weighted (a : Fin N → ℝ) (w : Fin N → E → ℝ) (q : Fin N)
    (ha : ∑ i, a i = 1) (hq : a q ≠ 0) (hr : 1 - a q ≠ 0) :
    (a q)⁻¹ • (weighted a w univ - (1 - a q) • weighted a w (univ.erase q)) = w q := by
  have hs : ∑ i ∈ univ.erase q, a i = 1 - a q := by
    rw [eq_sub_iff_add_eq, sum_erase_add _ _ (mem_univ q), ha]
  unfold weighted
  rw [ha, inv_one, one_smul, hs, smul_inv_smul₀ hr,
    ← add_sum_erase univ (fun i => a i • w i) (mem_univ q), add_sub_cancel_right,
    inv_smul_smul₀ hq]

theorem square_error (w : Fin 2 → E → ℝ) (q : Fin 2) (e : E) :
    2 * (agg w e)^2 - (aggWithout w q e)^2 - (w q e)^2 =
      -((w 0 e - w 1 e)^2) / 2 := by
  have hr := congrFun (recover (N := 2) le_rfl w q) e
  norm_num [Pi.sub_apply, Pi.smul_apply] at hr
  rw [show aggWithout w q e = 2 * agg w e - w q e by linarith]
  fin_cases q <;> norm_num [agg, Fin.sum_univ_two] <;> ring

theorem square_counterexample :
    let w : Fin 2 → Unit → ℝ := fun i _ => if i = 0 then 0 else 2
    2 * (agg w ())^2 - (aggWithout w 0 ())^2 ≠ (w 0 ())^2 := by
  intro w
  have he := square_error w 0 ()
  norm_num [w] at he ⊢
  linarith

theorem same_mean (h : 0 < N) (w v : Fin N → E → ℝ) :
    agg w = agg v ↔ ∑ i, w i = ∑ i, v i := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  exact (smul_right_injective _ (inv_ne_zero hn)).eq_iff

def total (N : ℕ) (E : Type*) : (Fin N → E → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun w := ∑ i, w i
  map_add' w v := by simp [sum_add_distrib]
  map_smul' c w := by simp [smul_sum]

def families (N : ℕ) (m : E → ℝ) : AffineSubspace ℝ (Fin N → E → ℝ) :=
  AffineSubspace.mk' (fun _ => m) (LinearMap.ker (total N E))

theorem mem_families (h : 0 < N) (m : E → ℝ) (w : Fin N → E → ℝ) :
    w ∈ families N m ↔ agg w = m := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have hc : agg (fun _ : Fin N => m) = m := by
    simp only [agg, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ hn]
  rw [families, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub,
    sub_eq_zero]
  exact (same_mean h w (fun _ => m)).symm.trans (by rw [hc])

theorem direction_families (m : E → ℝ) :
    (families N m).direction = LinearMap.ker (total N E) :=
  AffineSubspace.direction_mk' _ _

theorem dimension_families [Fintype E] (h : 0 < N) (m : E → ℝ) :
    Module.finrank ℝ (families N m).direction = (N - 1) * Fintype.card E := by
  have hs : Function.Surjective (total N E) := by
    intro x
    refine ⟨fun i => if i = (⟨0,h⟩ : Fin N) then x else 0, ?_⟩
    change (∑ i : Fin N, if i = (⟨0,h⟩ : Fin N) then x else 0) = x
    simp
  have hr := (total N E).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hr
  simp [Module.finrank_pi_fintype] at hr
  rw [direction_families, Nat.sub_mul, one_mul]
  omega

theorem named_collision [Nonempty E] (h : 2 ≤ N) (q : Fin N) :
    ∃ w v : Fin N → E → ℝ, agg w = agg v ∧ w q ≠ v q := by
  let _ : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr h
  obtain ⟨r, hr⟩ := exists_ne q
  refine ⟨fun i => if i = q then 1 else 0, fun i => if i = r then 1 else 0,
    (same_mean (by omega) _ _).mpr (by simp), ?_⟩
  simp [Ne.symm hr]

theorem no_recovery [Nonempty E] (h : 2 ≤ N) (q : Fin N) (f : (E → ℝ) → E → ℝ) :
    ¬ ∀ w : Fin N → E → ℝ, f (agg w) = w q := by
  obtain ⟨w,v,he,hne⟩ := named_collision (E := E) h q
  intro hf
  exact hne (by rw [← hf w, ← hf v, he])

theorem mean_not_injective [Nonempty E] (h : 2 ≤ N) :
    ¬ Function.Injective (agg (N := N) (E := E)) := by
  obtain ⟨w,v,he,hne⟩ := named_collision (E := E) h ⟨0, by omega⟩
  exact fun hi => hne (congrFun (hi he) _)

theorem observations_injective (h : 2 ≤ N) :
    Function.Injective (fun w : Fin N → E → ℝ => (agg w, aggWithout w)) := by
  intro w v he
  obtain ⟨hm, ho⟩ := Prod.mk.inj he
  funext q
  rw [← recover h w q, ← recover h v q, hm, ho]

end Unification.CellBio.Networks
end

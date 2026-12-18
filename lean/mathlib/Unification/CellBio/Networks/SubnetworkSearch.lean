import Unification.CellBio.Networks.MessagePassing
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-!
# Exact search over small subnetworks

Enumerate subsets of a finite edge pool, enforce an edge budget and a
feasibility test, then remove any candidate beaten on total edge score.
This exhaustive reference search returns all ties and returns nothing
exactly when no candidate is feasible. A gap larger than twice the edge
budget times a uniform score error protects a strict winner.

**THESIS.** The returned set records which alternatives the score can
distinguish under the chosen constraints.
-/

noncomputable section
namespace Unification.CellBio.Networks

open Finset
variable {E : Type*} (pool : Finset E) (budget : ℕ) (ok : Finset E → Bool)

def candidates : Finset (Finset E) :=
  pool.powerset.filter fun s => s.card ≤ budget ∧ ok s = true

def score (x : E → ℝ) (s : Finset E) : ℝ := ∑ i ∈ s, x i

def winners (x : E → ℝ) : Finset (Finset E) :=
  let c := candidates pool budget ok
  c.filter fun s => (c.filter fun t => score x s < score x t).card = 0

theorem feasible_iff (s : Finset E) :
    s ∈ candidates pool budget ok ↔ s ⊆ pool ∧ s.card ≤ budget ∧ ok s = true := by
  simp [candidates]

theorem winner_iff (x : E → ℝ) (s : Finset E) :
    s ∈ winners pool budget ok x ↔ s ∈ candidates pool budget ok ∧
      ∀ t ∈ candidates pool budget ok, score x t ≤ score x s := by
  simp [winners, Finset.filter_eq_empty_iff]

theorem search_nonempty (x : E → ℝ) :
    (winners pool budget ok x).Nonempty ↔ (candidates pool budget ok).Nonempty := by
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨s, ((winner_iff pool budget ok x s).mp hs).1⟩
  · intro h
    obtain ⟨s,hs,hm⟩ := exists_max_image _ (score x) h
    exact ⟨s, (winner_iff pool budget ok x s).mpr ⟨hs,hm⟩⟩

theorem score_error {x y : E → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (err : ∀ i, |x i - y i| ≤ ε) {s : Finset E} (hs : s.card ≤ budget) :
    |score x s - score y s| ≤ budget * ε := by
  unfold score
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, |x i - y i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, ε := sum_le_sum fun i _ => err i
    _ = s.card * ε := by simp
    _ ≤ budget * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hε

theorem stable_winner {x y : E → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (err : ∀ i, |x i - y i| ≤ ε) {s : Finset E} (hs : s ∈ candidates pool budget ok)
    (gap : ∀ t ∈ candidates pool budget ok, t ≠ s →
      score x t + 2 * budget * ε < score x s) :
    ∀ t, t ∈ winners pool budget ok y ↔ t = s := by
  have bound : ∀ t ∈ candidates pool budget ok, |score x t - score y t| ≤ budget * ε :=
    fun t ht => score_error budget hε err ((feasible_iff pool budget ok t).mp ht).2.1
  have strict : ∀ t ∈ candidates pool budget ok, t ≠ s → score y t < score y s := by
    intro t ht hne
    linarith [(abs_le.mp (bound s hs)).2, (abs_le.mp (bound t ht)).1, gap t ht hne]
  intro t
  rw [winner_iff]
  constructor
  · rintro ⟨ht,hm⟩
    by_contra hne
    exact (strict t ht hne).not_ge (hm s hs)
  · rintro rfl
    refine ⟨hs, fun u hu => ?_⟩
    by_cases he : u = t
    · exact le_of_eq (congrArg (score y) he)
    · exact (strict u hu he).le

/-- A stopping test for the winning subset, using just one more update. -/
theorem certified_stop [Fintype E] (a : E → E → ℝ) (b x : E → ℝ)
    {k : NNReal} (hk : k < 1) (rows : ∀ i, ∑ j, |a i j| ≤ (k : ℝ))
    {s : Finset E} (hs : s ∈ candidates pool budget ok)
    (gap : ∀ t ∈ candidates pool budget ok, t ≠ s →
      score x t + 2 * budget * (dist x (messageStep a b x) / (1 - (k : ℝ))) < score x s) :
    ∃ z, messageStep a b z = z ∧ ∀ t, t ∈ winners pool budget ok z ↔ t = s := by
  obtain ⟨z,hz,_,_,bound⟩ := message_limit a b hk rows
  refine ⟨z,hz,stable_winner pool budget ok (dist_nonneg.trans (bound x)) ?_ hs gap⟩
  intro i
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist x z i).trans (bound x)

end Unification.CellBio.Networks
end

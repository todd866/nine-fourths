import Unification.RegistrationSpine.PhaseBlind

/-!
# Concentration of the captured power, with arbitrary starting phases

The real-projection estimate applies to two fixed translates of the
label interval. Neither a preferred direction nor a phase ensemble
is used in the conclusion. No independence across labels is required.
-/
namespace Unification.RegistrationSpine.PowerTail
open PhaseBlind TimeInfiniteD TimeLineHull AlignmentRare MeasureTheory Set Filter Real
open scoped Topology
noncomputable section

def occupation (S : Set ℝ) (T : ℝ) := volume.real (S ∩ Icc 0 T) / T
def bright (P : ℕ) (θ : PrimeTorus) (r : ℝ) :=
  {t : ℝ | 2*r^2 ≤ ‖signal P θ t‖^2}

theorem window {S : Set ℝ} (T : ℝ) : volume (S ∩ Icc 0 T) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Icc]; finiteness)
    (measure_mono (inter_subset_right (s := S) (t := Icc 0 T)))

theorem occupation_mono {S R : Set ℝ} (sub : S ⊆ R) {T : ℝ} (ht : 0 ≤ T) :
    occupation S T ≤ occupation R T :=
  div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter sub Subset.rfl) (window T)) ht

def line (P : ℕ) (a u : ℝ) := {t : ℝ | a*Nat.primeCounting P ≤ |primeReading P (t+u)|}

theorem translated (P : ℕ) (a : ℝ) {u T : ℝ} (hu : 0 ≤ u) (ht : 0 < T) :
    occupation (line P a u) T ≤
      alignFracAbs P (a*Nat.primeCounting P) (T+u) * ((T+u)/T) := by
  let S := {t : ℝ | t ∈ Icc 0 (T+u) ∧ a*Nat.primeCounting P ≤ |primeReading P t|}
  have sub : line P a u ∩ Icc 0 T ⊆ (fun t => t+u) ⁻¹' S := by
    rintro t ⟨e,l,h⟩
    exact ⟨⟨add_nonneg l hu,add_le_add h le_rfl⟩,e⟩
  have fin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; finiteness)
      (measure_mono (show S ⊆ Icc 0 (T+u) from fun _ h => h.1))
  have h := measureReal_mono (μ := volume) sub (by rw [measure_preimage_add_right]; exact fin)
  rw [measureReal_def,measureReal_def,measure_preimage_add_right] at h
  have p : 0 < T+u := by linarith
  change _ ≤ volume.real S / (T+u) * ((T+u)/T)
  rw [← mul_div_assoc,div_mul_cancel₀ _ p.ne']
  exact div_le_div_of_nonneg_right h ht.le

theorem line_tail {P : ℕ} (n : 0 < Nat.primeCounting P) {a u ε : ℝ} (pa : 0 < a)
    (hu : 0 ≤ u) (pe : 0 < ε) :
    ∀ᶠ T in atTop, occupation (line P a u) T ≤
      2 * exp (-(a^2 * Nat.primeCounting P)) + ε := by
  let N := (Nat.primeCounting P : ℝ)
  have pn : 0 < N := by unfold N; exact_mod_cast n
  let C := 2 * exp (-(a^2 * N)) + ε/2
  have lim : Tendsto (fun T : ℝ => C*((T+u)/T)) atTop (𝓝 C) := by
    have l := (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_nhds (x := u) |>.div_atTop tendsto_id)
    rw [add_zero] at l
    have z := l.const_mul C
    rw [mul_one] at z
    apply z.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp
    field_simp
  have bound := (tendsto_atTop_add_const_right atTop u tendsto_id).eventually
    (eventually_alignFracAbs_le P (mul_pos pa pn) (half_pos pe))
  have e : (a*N)^2/N = a^2*N := by field_simp
  filter_upwards [bound,lim.eventually (gt_mem_nhds (show C < C+ε/2 by linarith)),
    eventually_gt_atTop (0:ℝ)] with T h c ht
  have top : alignFracAbs P (a*N) (T+u) ≤ C := by
    unfold C
    rw [← e]
    exact h
  apply (translated P a hu ht).trans
  apply (mul_le_mul_of_nonneg_right top (by positivity : 0 ≤ (T+u)/T)).trans
  exact (le_of_lt c).trans (by unfold C N; linarith)

theorem eventual {P : ℕ} (n : 0 < Nat.primeCounting P) (θ : PrimeTorus)
    {a r ε : ℝ} (pa : 0 < a) (lt : a < r) (pe : 0 < ε) :
    ∀ᶠ T in atTop, occupation (bright P θ r) T ≤ 4*exp (-(a^2 * Nat.primeCounting P)) + ε := by
  obtain ⟨u,hu,v,hv,cover⟩ := projections n θ lt
  filter_upwards [line_tail n pa hu (half_pos pe), line_tail n pa hv (half_pos pe),
    eventually_gt_atTop (0:ℝ)] with T x y ht
  let A := line P a u ∩ Icc 0 T
  let B := line P a v ∩ Icc 0 T
  have sub : bright P θ r ∩ Icc 0 T ⊆ A ∪ B := by
    rintro t ⟨h,w⟩
    exact (cover t h).imp (fun a => ⟨a,w⟩) (fun b => ⟨b,w⟩)
  have small : A ∪ B ⊆ Icc 0 T := union_subset (fun _ h => h.2) (fun _ h => h.2)
  have fin : volume (A ∪ B) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; finiteness) (measure_mono small)
  have h := (measureReal_mono sub fin).trans (measureReal_union_le A B)
  have d := div_le_div_of_nonneg_right h ht.le
  rw [add_div] at d
  exact d.trans ((add_le_add x y).trans (by linarith))

theorem power_tail {P : ℕ} (n : 0 < Nat.primeCounting P) (θ : PrimeTorus)
    {r : ℝ} (pr : 0 < r) :
    limsup (occupation (bright P θ r)) atTop ≤ 4 * exp (-(r^2 * Nat.primeCounting P)) := by
  have cont : Continuous (fun a : ℝ => 4 * exp (-(a^2 * Nat.primeCounting P))) := by fun_prop
  apply ge_of_tendsto (cont.continuousWithinAt (s := Iio r) (x := r))
  filter_upwards [Ioo_mem_nhdsLT pr] with a h
  exact limsup_le_of_forall ((eventually_gt_atTop (0:ℝ)).mono
    (fun _ ht => div_nonneg measureReal_nonneg ht.le)) (fun _ e => eventual n θ h.1 h.2 e)

end
end Unification.RegistrationSpine.PowerTail
#print axioms Unification.RegistrationSpine.PowerTail.window
#print axioms Unification.RegistrationSpine.PowerTail.occupation_mono
#print axioms Unification.RegistrationSpine.PowerTail.translated
#print axioms Unification.RegistrationSpine.PowerTail.line_tail
#print axioms Unification.RegistrationSpine.PowerTail.eventual
#print axioms Unification.RegistrationSpine.PowerTail.power_tail

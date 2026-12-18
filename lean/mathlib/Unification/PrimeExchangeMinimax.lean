import Unification.PrimeExchangeReadout

/-!
# Exact worst-case error for the exchange detector

At a quarter period, action is affine in the lifted partner angle. For
an angle in the first quadrant, clip its feasible interval to that
quadrant and estimate the cosine by the midpoint of the possible cosine
values. The largest variation occurs at the high-angle end. A common
reading for the two extreme cases there gives the matching lower bound.

The baseline, coupling, local angle and sample time are known exactly.
Only the measured action has additive error.
-/

noncomputable section
namespace Unification.PrimeTransport.Exchange

open Real

def span (c ε : ℝ) : ℝ := min (2*ε/c) (π/2)

def lowerAngle (A c θ ε m : ℝ) : ℝ := max 0 (θ + (m-A)/c - ε/c)

def upperAngle (A c θ ε m : ℝ) : ℝ := min (π/2) (θ + (m-A)/c + ε/c)

def midrange (A c θ ε m : ℝ) : ℝ :=
  (cos (lowerAngle A c θ ε m) + cos (upperAngle A c θ ε m)) / 2

theorem span_mem {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) :
    span c ε ∈ Set.Icc 0 (π/2) :=
  ⟨le_min (by positivity) (by positivity), min_le_right _ _⟩

theorem feasible_iff (A c θ ε m φ : ℝ) (hc : 0 < c) :
    φ ∈ Set.Icc (lowerAngle A c θ ε m) (upperAngle A c θ ε m) ↔
      φ ∈ Set.Icc 0 (π/2) ∧ |m - action A c θ φ (π/2)| ≤ ε := by
  have he : θ + (m-A)/c - φ = (m - action A c θ φ (π/2))/c := by
    rw [action, impulse, sin_pi_div_two]
    field_simp
    ring
  have heabs : |θ + (m-A)/c - φ| = |m - action A c θ φ (π/2)| / c := by
    rw [he, abs_div, abs_of_pos hc]
  rw [← div_le_div_iff_of_pos_right hc (a := |m - action A c θ φ (π/2)|) (b := ε), ← heabs]
  simp only [lowerAngle, upperAngle, Set.mem_Icc, max_le_iff, le_min_iff, abs_le]
  constructor
  · rintro ⟨⟨ha,hb⟩,hc',hd⟩
    exact ⟨⟨ha,hc'⟩,by linarith,by linarith⟩
  · rintro ⟨⟨ha,hb⟩,hc',hd⟩
    exact ⟨⟨ha,by linarith⟩,hb,by linarith⟩

/-- A first-quadrant interval of length at most s loses at most sin s in cosine. -/
theorem cosine_width {u v s : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ π/2)
    (hw : v-u ≤ s) (hs : s ≤ π/2) : cos u - cos v ≤ sin s := by
  have hx := sub_nonneg.mpr huv
  have hcos := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hv
  have hsin : 0 ≤ sin (v-u) :=
    sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos])
  have he : cos u = cos v * cos (v-u) + sin v * sin (v-u) := by
    rw [← cos_sub, sub_sub_cancel]
  have ha := mul_le_mul_of_nonneg_left (cos_le_one (v-u)) hcos
  have hb := mul_le_mul_of_nonneg_right (sin_le_one v) hsin
  have hd := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hs hw
  linarith only [he, ha, hb, hd]

theorem minimax_upper (A c θ ε : ℝ) (hc : 0 < c) (hε : 0 ≤ ε)
    {φ m : ℝ} (hφ : φ ∈ Set.Icc 0 (π/2)) (hm : |m - action A c θ φ (π/2)| ≤ ε) :
    |midrange A c θ ε m - cos φ| ≤ sin (span c ε) / 2 := by
  let u := lowerAngle A c θ ε m
  let v := upperAngle A c θ ε m
  have ht : φ ∈ Set.Icc u v := (feasible_iff A c θ ε m φ hc).mpr ⟨hφ,hm⟩
  have hu : 0 ≤ u := le_max_left _ _
  have hv : v ≤ π/2 := min_le_left _ _
  have hw : v-u ≤ span c ε := by
    refine le_min ?_ (by linarith)
    have ha : θ + (m-A)/c - ε/c ≤ u := le_max_right _ _
    have hb : v ≤ θ + (m-A)/c + ε/c := min_le_right _ _
    rw [mul_div_assoc]
    linarith only [ha,hb]
  have hwidth := cosine_width hu (ht.1.trans ht.2) hv hw (span_mem hc hε).2
  have hleft := cos_le_cos_of_nonneg_of_le_pi hu (by linarith [pi_pos,hφ.2]) ht.1
  have hright := cos_le_cos_of_nonneg_of_le_pi hφ.1 (by linarith [pi_pos]) ht.2
  change |(cos u + cos v) / 2 - cos φ| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hwidth,hleft,hright]

/-- The high-angle endpoints have a common noisy reading. -/
theorem minimax_pair (A c θ ε : ℝ) (hc : 0 < c) (hε : 0 ≤ ε) (predict : ℝ → ℝ) :
    ∃ m : ℝ, |m - action A c θ (π/2) (π/2)| ≤ ε ∧
      |m - action A c θ (π/2 - span c ε) (π/2)| ≤ ε ∧
      (sin (span c ε)/2 ≤ |predict m - cos (π/2)| ∨
       sin (span c ε)/2 ≤ |predict m - cos (π/2 - span c ε)|) := by
  let u := action A c θ (π/2) (π/2)
  let v := action A c θ (π/2 - span c ε) (π/2)
  let m := (u+v)/2
  have he : u-v = c * span c ε := by
    unfold u v action impulse
    rw [sin_pi_div_two]
    ring
  have h0 := mul_nonneg hc.le (span_mem hc hε).1
  have h1 := (le_div_iff₀ hc).mp (show span c ε ≤ 2*ε/c from min_le_left _ _)
  refine ⟨m, ?_, ?_, ?_⟩
  · change |(u+v)/2-u| ≤ ε
    rw [abs_le]
    constructor <;> linarith only [he,h0,h1,hε]
  · change |(u+v)/2-v| ≤ ε
    rw [abs_le]
    constructor <;> linarith only [he,h0,h1,hε]
  · rw [cos_pi_div_two, sub_zero, cos_pi_div_two_sub]
    by_cases hp : sin (span c ε)/2 ≤ predict m
    · exact Or.inl (hp.trans (le_abs_self _))
    · exact Or.inr (le_trans (by linarith only [hp] :
        sin (span c ε)/2 ≤ -(predict m - sin (span c ε))) (neg_le_abs _))

theorem minimax_lower (A c θ ε : ℝ) (hc : 0 < c) (hε : 0 ≤ ε) (predict : ℝ → ℝ) :
    ∃ m φ : ℝ, φ ∈ Set.Icc 0 (π/2) ∧ |m - action A c θ φ (π/2)| ≤ ε ∧
      sin (span c ε)/2 ≤ |predict m - cos φ| := by
  obtain ⟨m,hm,hv,hp | hp⟩ := minimax_pair A c θ ε hc hε predict
  · exact ⟨m,π/2,⟨by positivity,le_rfl⟩,hm,hp⟩
  · obtain ⟨hs,ht⟩ := span_mem hc hε
    exact ⟨m,π/2-span c ε,⟨sub_nonneg.mpr ht,sub_le_self _ hs⟩,hv,hp⟩

theorem angular_resolution_iff (A c θ ε : ℝ) (hc : 0 < c) (hε : 0 ≤ ε) :
    (∃ predict : ℝ → ℝ, ∀ φ ∈ Set.Icc 0 (π/2), ∀ m : ℝ,
      |m - action A c θ φ (π/2)| ≤ ε → |predict m - cos φ| < 1/2) ↔
    ε < c*π/4 := by
  constructor
  · rintro ⟨predict,hp⟩
    apply (binary_resolution_iff A c θ hc).mp
    refine ⟨predict,fun φ hφ => hp φ ?_⟩
    rcases hφ with rfl | rfl
    · exact ⟨le_rfl,by positivity⟩
    · exact ⟨by positivity,le_rfl⟩
  · intro he
    have hs : span c ε < π/2 :=
      lt_of_le_of_lt (min_le_left _ _) ((div_lt_iff₀ hc).mpr (by linarith only [he]))
    have ht := sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [pi_pos, (span_mem hc hε).1]) le_rfl hs
    rw [sin_pi_div_two] at ht
    refine ⟨midrange A c θ ε, fun φ hφ m hm => ?_⟩
    exact (minimax_upper A c θ ε hc hε hφ hm).trans_lt (by linarith only [ht])

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.span_mem
#print axioms Unification.PrimeTransport.Exchange.feasible_iff
#print axioms Unification.PrimeTransport.Exchange.cosine_width
#print axioms Unification.PrimeTransport.Exchange.minimax_upper
#print axioms Unification.PrimeTransport.Exchange.minimax_pair
#print axioms Unification.PrimeTransport.Exchange.minimax_lower
#print axioms Unification.PrimeTransport.Exchange.angular_resolution_iff

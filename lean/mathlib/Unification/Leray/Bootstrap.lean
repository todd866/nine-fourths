import Unification.Leray.Reduction

/-!
# The bootstrap: the mild integral inequality gives the doubling step

This is step (B4) of the formalisation of Leray's lower bound. For a smooth Navier–Stokes
solution, the Duhamel formula, the `L∞` contraction of the heat semigroup and the Oseen kernel
bound `‖e^{ντΔ} P ∇·F‖_∞ ≤ C (ντ)^{-1/2} ‖F‖_∞` give, for `M(t) = ‖u(t)‖_∞`,

    M(t) ≤ M(t₀) + F (t − t₀) + (C / √ν) ∫_{t₀}^t M(s)² (t − s)^{-1/2} ds        (★)

where `F` bounds `‖e^{ντΔ} P f‖_∞` for the force. This module takes (★) as the hypothesis
`IntegralBound` and proves the doubling estimate of `Unification.Leray.Reduction` from it, with
`c₀ = 1 / (256 C²)`.

**THEOREM** (`doubling_of_integralBound`). If `M ≥ 0` is continuous on `[0, T)` and satisfies
(★), then `DoublingStep M T c₀ ν B★` holds for every floor `B★ > 0` with `2 F c₀ ν ≤ B★³`.

**THEOREM** (`leray_of_integralBound`). Under (★), if `M` is unbounded near `T`, there is a
`t₁ < T` with `M t ≥ √(c₀ ν / (T − t))` for all `t ∈ [t₁, T)`.

**THEOREM** (`leray_of_integralBound_unforced`). With `F = 0`, the bound holds on all of
`[0, T)`, and `c = √c₀ = 1 / (16 C)` depends only on the Oseen constant `C`.

The bootstrap is the first-exit argument. Let `s★` be the first time in `[t₀, t]` at which
`M = 2B`. Before `s★`, `M < 2B`, so (★) at `s★` gives
`M(s★) ≤ B + B/2 + (C/√ν) 4B² · 2 √(s★ − t₀) < 2B` while `B² (s★ − t₀) < c₀ ν`.
-/

namespace Unification.Leray

open Set MeasureTheory intervalIntegral

noncomputable section

/-- The mild integral inequality (★) for `M(t) = ‖u(t)‖_∞`, with Oseen constant `C`, viscosity
`ν` and force bound `F`. -/
def IntegralBound (M : ℝ → ℝ) (T C ν F : ℝ) : Prop :=
  ∀ t₀ ∈ Ico 0 T, ∀ t ∈ Ico t₀ T,
    M t ≤ M t₀ + F * (t - t₀) +
      C / Real.sqrt ν * ∫ s in t₀..t, M s ^ 2 * (t - s) ^ (-(1 / 2 : ℝ))

/-- The bootstrap constant `c₀ = 1 / (256 C²)`. -/
def bootConst (C : ℝ) : ℝ := 1 / (256 * C ^ 2)

lemma bootConst_pos {C : ℝ} (hC : 0 < C) : 0 < bootConst C := by
  unfold bootConst; positivity

/-! ## The kernel `(b − s)^{-1/2}` -/

lemma kernel_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable (fun s => (b - s) ^ (-(1 / 2 : ℝ))) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := b - a) (b := b - b)
    (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left b
  simpa using h

/-- `∫_a^b (b − s)^{-1/2} ds = 2 √(b − a)`. -/
lemma kernel_integral (a b : ℝ) :
    ∫ s in a..b, (b - s) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt (b - a) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ (-(1 / 2 : ℝ))) b, sub_self,
    integral_rpow (Or.inl (by norm_num))]
  rw [Real.zero_rpow (by norm_num), Real.sqrt_eq_rpow]
  norm_num
  ring

/-- If `0 ≤ M ≤ K` on `[a, b)`, then `∫_a^b M(s)² (b − s)^{-1/2} ds ≤ 2 K² √(b − a)`. -/
lemma integral_le_of_bound {M : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hM : ∀ s ∈ Ico a b, 0 ≤ M s ∧ M s ≤ K) :
    ∫ s in a..b, M s ^ 2 * (b - s) ^ (-(1 / 2 : ℝ)) ≤ K ^ 2 * (2 * Real.sqrt (b - a)) := by
  rw [← kernel_integral a b, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine integral_mono_of_nonneg ?_ ?_ ?_
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [hs.2]) _)
  · exact ((kernel_intervalIntegrable a b).const_mul (K ^ 2)).1
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    rcases eq_or_lt_of_le hs.2 with h | h
    · simp [h]
    · obtain ⟨h0, hK⟩ := hM s ⟨hs.1.le, h⟩
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hK 2)
        (Real.rpow_nonneg (by linarith) _)

/-! ## The bootstrap -/

/-- **THEOREM** (bootstrap). Under (★), with `M ≥ 0` continuous on `[0, T)`, `C, ν > 0` and
`F ≥ 0`: from any level `B > 0` with `2 F c₀ ν ≤ B³` and `M t₀ ≤ B`, `M < 2B` on `[t₀, t]`
whenever `B² (t − t₀) < c₀ ν`. -/
theorem lt_two_mul_of_integralBound {M : ℝ → ℝ} {T C ν F : ℝ} (hC : 0 < C) (hν : 0 < ν)
    (hF : 0 ≤ F) (hcont : ContinuousOn M (Ico 0 T)) (hnn : ∀ t ∈ Ico 0 T, 0 ≤ M t)
    (hint : IntegralBound M T C ν F) {t₀ B : ℝ} (ht₀ : t₀ ∈ Ico 0 T) (hB : 0 < B)
    (hBF : 2 * F * (bootConst C * ν) ≤ B ^ 3) (hM₀ : M t₀ ≤ B) {t : ℝ} (ht : t ∈ Ico t₀ T)
    (hcov : B ^ 2 * (t - t₀) < bootConst C * ν) :
    ∀ s ∈ Icc t₀ t, M s < 2 * B := by
  by_contra hbad
  simp only [not_forall, not_lt] at hbad
  obtain ⟨s₁, hs₁, hs₁big⟩ := hbad
  have hsub : Icc t₀ t ⊆ Ico 0 T := fun s hs => ⟨ht₀.1.trans hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  set S := Icc t₀ t ∩ M ⁻¹' Ici (2 * B) with hS
  have hSclosed : IsClosed S := (hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Ici
  have hSne : S.Nonempty := ⟨s₁, hs₁, hs₁big⟩
  have hSbdd : BddBelow S := ⟨t₀, fun s hs => hs.1.1⟩
  set s := sInf S with hsdef
  have hsS : s ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hsI : s ∈ Icc t₀ t := hsS.1
  have hsbig : 2 * B ≤ M s := hsS.2
  -- before the first exit, `M < 2B`
  have hbefore : ∀ r ∈ Ico t₀ s, 0 ≤ M r ∧ M r ≤ 2 * B := by
    intro r hr
    have hrI : r ∈ Icc t₀ t := ⟨hr.1, hr.2.le.trans hsI.2⟩
    refine ⟨hnn r (hsub hrI), ?_⟩
    by_contra hgt
    have hrS : r ∈ S := ⟨hrI, le_of_lt (not_le.mp hgt)⟩
    exact absurd (csInf_le hSbdd hrS) (not_le.mpr hr.2)
  have hsT : s ∈ Ico t₀ T := ⟨hsI.1, lt_of_le_of_lt hsI.2 ht.2⟩
  have hstar := hint t₀ ht₀ s hsT
  have hgap : 0 ≤ s - t₀ := sub_nonneg.mpr hsI.1
  have hgap' : s - t₀ ≤ t - t₀ := by linarith [hsI.2]
  have hcov' : B ^ 2 * (s - t₀) < bootConst C * ν :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hgap' (sq_nonneg B)) hcov
  have hI := integral_le_of_bound hsI.1 hbefore
  have hc₀ : 0 < bootConst C := bootConst_pos hC
  -- the force term is at most `B / 2`
  have hforce : F * (s - t₀) ≤ B / 2 := by
    have h1 : F * (s - t₀) * B ^ 2 ≤ F * (bootConst C * ν) := by
      have := mul_le_mul_of_nonneg_left hcov'.le hF
      nlinarith
    have hB2 : 0 < B ^ 2 := by positivity
    have h2 : F * (bootConst C * ν) ≤ B ^ 3 / 2 := by linarith
    have : F * (s - t₀) * B ^ 2 ≤ B / 2 * B ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this hB2
  -- the nonlinear term is less than `B / 2`
  have hsqrt : Real.sqrt (s - t₀) < Real.sqrt (bootConst C * ν) / B := by
    rw [lt_div_iff₀ hB, ← Real.sqrt_sq hB.le, ← Real.sqrt_mul hgap, mul_comm]
    exact Real.sqrt_lt_sqrt (by positivity) hcov'
  have hc₀sqrt : Real.sqrt (bootConst C * ν) = Real.sqrt ν / (16 * C) := by
    rw [Real.sqrt_mul hc₀.le, bootConst, Real.sqrt_div' _ (by positivity),
      Real.sqrt_mul' _ (sq_nonneg C), Real.sqrt_sq hC.le,
      show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_one]
    field_simp
  have hsν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hnl : C / Real.sqrt ν * ((2 * B) ^ 2 * (2 * Real.sqrt (s - t₀))) < B / 2 := by
    rw [hc₀sqrt] at hsqrt
    have hk : 0 < C / Real.sqrt ν * ((2 * B) ^ 2 * 2) := by positivity
    calc C / Real.sqrt ν * ((2 * B) ^ 2 * (2 * Real.sqrt (s - t₀)))
        = C / Real.sqrt ν * ((2 * B) ^ 2 * 2) * Real.sqrt (s - t₀) := by ring
      _ < C / Real.sqrt ν * ((2 * B) ^ 2 * 2) * (Real.sqrt ν / (16 * C) / B) :=
          mul_lt_mul_of_pos_left hsqrt hk
      _ = B / 2 := by field_simp; ring
  have hCν : 0 ≤ C / Real.sqrt ν := by positivity
  have := mul_le_mul_of_nonneg_left hI hCν
  linarith

/-- **THEOREM** (the doubling step from (★)). With `c₀ = 1/(256 C²)`, (★) gives
`DoublingStep M T c₀ ν B★` for every `B★ > 0` with `2 F c₀ ν ≤ B★³`. -/
theorem doubling_of_integralBound {M : ℝ → ℝ} {T C ν F Bstar : ℝ} (hC : 0 < C) (hν : 0 < ν)
    (hF : 0 ≤ F) (hcont : ContinuousOn M (Ico 0 T)) (hnn : ∀ t ∈ Ico 0 T, 0 ≤ M t)
    (hint : IntegralBound M T C ν F) (hBs : 0 < Bstar)
    (hBF : 2 * F * (bootConst C * ν) ≤ Bstar ^ 3) :
    DoublingStep M T (bootConst C) ν Bstar := by
  intro t₀ ht₀ B hBB hM₀ t ht hcov
  have hB : 0 < B := lt_of_lt_of_le hBs hBB
  have hBF' : 2 * F * (bootConst C * ν) ≤ B ^ 3 :=
    hBF.trans (pow_le_pow_left₀ hBs.le hBB 3)
  exact (lt_two_mul_of_integralBound hC hν hF hcont hnn hint ht₀ hB hBF' hM₀ ht hcov t
    ⟨ht.1, le_rfl⟩).le

/-- **THEOREM** (Leray's lower bound from (★), forced case). If `M ≥ 0` is continuous on
`[0, T)`, satisfies (★) and is unbounded near `T`, then there is `t₁ ∈ [0, T)` with
`√(c₀ ν / (T − t)) ≤ M t` for every `t ∈ [t₁, T)`, where `c₀ = 1/(256 C²)`. -/
theorem leray_of_integralBound {M : ℝ → ℝ} {T C ν F : ℝ} (hT : 0 < T) (hC : 0 < C)
    (hν : 0 < ν) (hF : 0 ≤ F) (hcont : ContinuousOn M (Ico 0 T))
    (hnn : ∀ t ∈ Ico 0 T, 0 ≤ M t) (hint : IntegralBound M T C ν F)
    (hunb : UnboundedNear M T) :
    ∃ t₁ ∈ Ico 0 T, ∀ t ∈ Ico t₁ T, Real.sqrt (bootConst C * ν / (T - t)) ≤ M t := by
  have hc₀ : 0 < bootConst C * ν := mul_pos (bootConst_pos hC) hν
  -- the floor `B★ = 1 + 2 F c₀ ν` satisfies `2 F c₀ ν ≤ B★³`
  set Bstar := 1 + 2 * F * (bootConst C * ν) with hBs
  have hBs0 : 1 ≤ Bstar := by
    have : 0 ≤ 2 * F * (bootConst C * ν) := by positivity
    linarith
  have hBF : 2 * F * (bootConst C * ν) ≤ Bstar ^ 3 := by
    have h1 : Bstar ≤ Bstar ^ 3 := by
      have : 1 ≤ Bstar ^ 2 := one_le_pow₀ hBs0
      nlinarith
    linarith
  have hstep := doubling_of_integralBound hC hν hF hcont hnn hint (by linarith) hBF
  set t₁ := max 0 (T - bootConst C * ν / (2 * Bstar ^ 2)) with ht₁
  have hB2 : 0 < Bstar ^ 2 := by positivity
  have ht₁T : t₁ < T := by
    rw [ht₁, max_lt_iff]
    refine ⟨hT, ?_⟩
    have : 0 < bootConst C * ν / (2 * Bstar ^ 2) := by positivity
    linarith
  refine ⟨t₁, ⟨le_max_left _ _, ht₁T⟩, fun t ht => ?_⟩
  have htI : t ∈ Ico 0 T := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
  refine lower_bound_of_doubling hstep hunb htI (hnn t htI) ?_
  have hle : T - t ≤ bootConst C * ν / (2 * Bstar ^ 2) := by
    have := (le_max_right 0 (T - bootConst C * ν / (2 * Bstar ^ 2))).trans ht.1
    linarith
  calc Bstar ^ 2 * (T - t) ≤ Bstar ^ 2 * (bootConst C * ν / (2 * Bstar ^ 2)) :=
        mul_le_mul_of_nonneg_left hle hB2.le
    _ = bootConst C * ν / 2 := by field_simp
    _ < bootConst C * ν := by linarith

/-- **THEOREM** (Leray's lower bound from (★), unforced case). If `M ≥ 0` is continuous on
`[0, T)`, satisfies (★) with `F = 0` and is unbounded near `T`, then `√(c₀ ν / (T − t)) ≤ M t`
for every `t ∈ [0, T)`, with `c₀ = 1/(256 C²)`. -/
theorem leray_of_integralBound_unforced {M : ℝ → ℝ} {T C ν : ℝ} (hC : 0 < C)
    (hν : 0 < ν) (hcont : ContinuousOn M (Ico 0 T)) (hnn : ∀ t ∈ Ico 0 T, 0 ≤ M t)
    (hint : IntegralBound M T C ν 0) (hunb : UnboundedNear M T) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Real.sqrt (bootConst C * ν / (T - t)) ≤ M t := by
  refine lower_bound_of_doubling_all (mul_pos (bootConst_pos hC) hν) (fun Bstar hBs => ?_)
    hunb hnn ht
  exact doubling_of_integralBound hC hν le_rfl hcont hnn hint hBs (by simp; positivity)

/-- `√(c₀ ν) = √ν / (16 C)`: with no force, Leray's constant is `c = 1 / (16 C)`. -/
theorem sqrt_bootConst_mul {C : ℝ} (ν : ℝ) (hC : 0 < C) :
    Real.sqrt (bootConst C * ν) = 1 / (16 * C) * Real.sqrt ν := by
  rw [Real.sqrt_mul (bootConst_pos hC).le, bootConst, Real.sqrt_div' _ (by positivity),
    Real.sqrt_mul' _ (sq_nonneg C), Real.sqrt_sq hC.le,
    show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_one]

end

end Unification.Leray

#print axioms Unification.Leray.kernel_integral
#print axioms Unification.Leray.integral_le_of_bound
#print axioms Unification.Leray.lt_two_mul_of_integralBound
#print axioms Unification.Leray.doubling_of_integralBound
#print axioms Unification.Leray.leray_of_integralBound
#print axioms Unification.Leray.leray_of_integralBound_unforced
#print axioms Unification.Leray.sqrt_bootConst_mul

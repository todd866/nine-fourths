import Unification.RegistrationHeat.SectorArea
import Unification.RegistrationHeat.HorizonForced
import Unification.Geometry.GaussPoint
import Unification.Geometry.NormalJet
import Unification.Geometry.StaticEinstein

/-!
# The whole, given by its cuts

At one point the whole is described by a sequence of cuts. Each cut is one ball
(`SectorArea.SectorBall`): links of entanglement cross its surface, and a reversible exchange moves
entanglement from the links into the matter inside.

**Given** (`Cuts`). The balls, sharing one `G`, `T`, `ħ` and `η`. `G` and `T` are symmetric matrices
and `η` is entanglement per area. Each ball has `ModularIsBoost` as a field: `−ln ρ` of its matter
is `2π/ħ` times its boost charge, up to a constant. `heat` and `identity` need no more than this.

**Assumed**, in the limit, in every rest frame `u`, per unit of the ball's weight `coef`.
* `area`: the links lose `η` times the area a small sphere lacks, `coef · (G + λ g)(u,u)`.
* `charge`: the energy the matter takes, as the ball's own flow measures it, is `T(u,u) + X`.
* `spent`: the waste goes to zero.

**Proved.** `einstein`: then `G + Λ g = α T`, `α = 8π/(4ħη)`, and the cuts' own values tend to `Λ`.
Also `spent_gives`, `one_side`, `no_cut_charge`, `no_cut_area`, `capacity_tendsto`,
`not_fixed_fraction`, `area_of_slices` (the geometry in `area`) and `static_order_face` (the rate of
time).

**NOT SHOWN.** Given any two of `area`, `charge` and `spent`, the third is equivalent to Einstein's
equation (`area_iff_einstein`, `charge_iff_einstein`, `spent_iff_einstein`). Nothing at a single
point ties `G` to a geometry. The field version does (`field_equation` in `WholeField.lean`).
-/

namespace Unification.RegistrationCore.Whole

open Matrix Filter Topology MeasurementAsErasure
open Unification.Jacobson (minkowskiMatrix minkowskiMatrix_isSymm basisVec basisVec_dotProduct_mulVec)
open Unification.EntanglementEquilibrium
open Unification.RegistrationCore.SectorArea (SectorBall)
open Unification.RegistrationCore.CutEquilibrium (symm_eq_smul_of_restFrame_bounded z0)
open Unification.RegistrationCore.ModularFlow Unification.RegistrationCore.EntropyFirstLaw
open Unification.RegistrationCore.CutStationarity (margL margM)
open Unification.Geometry Unification.Geometry.GaussPoint Unification.Geometry.NormalJet
open Unification.RegistrationCore.SectorArea.SectorBall (corr_nonneg_all)

noncomputable section

/-- The ball's weight: Jacobson's coefficient `Ω_{d−2} ℓ^d/(d² − 1)`. -/
abbrev co {d : ℕ} {A M : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype M] [DecidableEq M]
    (B : SectorBall d A M) : ℝ := areaDeficitCoefficient d B.ℓ

/-- A rest frame has `g(u,u) = −1`. -/
theorem restFrame_norm {u : Fin d → ℝ} (hu : IsRestFrame u) :
    u ⬝ᵥ (minkowskiMatrix d *ᵥ u) = -1 := hu.1


/-- **THEOREM** (a form that is not a multiple of the metric is unbounded on the rest frames). -/
theorem unbounded_of_not_smul {d : ℕ} (hd : 2 ≤ d) (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsSymm)
    (hnot : ¬ ∃ c : ℝ, M = c • minkowskiMatrix d) (K : ℝ) :
    ∃ u, IsRestFrame u ∧ K < |u ⬝ᵥ (M *ᵥ u)| := by
  by_contra h
  push Not at h
  exact hnot ⟨_, symm_eq_smul_of_restFrame_bounded hd M hM K h⟩

section Ball
variable {d : ℕ} {A ι : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype ι] [DecidableEq ι]
  (B : SectorBall d A ι)

/-- The books of one ball, with nothing assumed beyond the ball. The modular energy `(2π/ħ) ΔK` the
matter takes is its entropy gain plus `D`. It is also the links' entropy loss plus the waste
`D + I`. So it is at least what the links lose: Landauer's floor. -/
theorem heat (u : Fin d → ℝ) :
    2 * Real.pi / B.ħ * B.deltaK u = B.deltaS_matter u + B.remainder u ∧
    2 * Real.pi / B.ħ * B.deltaK u = -B.deltaS_links u + (B.remainder u + B.corr u) ∧
    -B.deltaS_links u ≤ 2 * Real.pi / B.ħ * B.deltaK u := by
  have h1 := B.matter_first_law u
  have h2 := B.balance_corr u
  have h3 := B.remainder_nonneg u
  have h4 := corr_nonneg_all B u
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The waste is strictly positive as soon as the matter's charge changes. -/
theorem waste_pos {u : Fin d → ℝ} (h : B.deltaK u ≠ 0) : 0 < B.remainder u + B.corr u := by
  have hD := B.remainder_nonneg u
  have hI := corr_nonneg_all B u
  rcases hD.lt_or_eq with hD | hD
  · linarith
  · exact absurd (by
      have hσ : margM (B.σJ u) = B.ρ :=
        ((quantumRelEnt_nonneg_and_eq_zero_iff (ker_of_faithful B.faithful _)).2).1 hD.symm
      simp only [SectorBall.deltaK, hσ, sub_self]) h
end Ball


/-! ## The three assumptions, as limits -/
section Limits
variable {d : ℕ} {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
  [∀ n, Nonempty (A n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]

/-- A whole given by its cuts: a sequence of balls that share `G`, `T`, `ħ` and `η`. Nothing is
assumed of the limit. -/
structure Cuts (d : ℕ) (A M : ℕ → Type*) [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    [∀ n, Nonempty (A n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)] where
  ball : ∀ n, SectorBall d (A n) (M n)
  G : Matrix (Fin d) (Fin d) ℝ
  T : Matrix (Fin d) (Fin d) ℝ
  ħ : ℝ
  η : ℝ
  G_eq : ∀ n, (ball n).einstein = G
  T_eq : ∀ n, (ball n).stress = T
  ħ_eq : ∀ n, (ball n).ħ = ħ
  η_eq : ∀ n, (ball n).η = η

namespace Cuts
variable (W : Cuts d A M)
/-- `α = 8π G_N`, with `G_N = 1/(4ħη)`. -/
def α : ℝ := 8 * Real.pi * Unification.Jacobson.newtonG W.ħ W.η
/-- The cosmological value of cut `n`: its reference curvature `λ` plus `α X`. -/
def lam (n : ℕ) : ℝ := (W.ball n).referenceCurvature + W.α * (W.ball n).X
/-- The `area` error of cut `n` in frame `u`, per unit of the ball's weight: the links' entropy
change over `η`, plus the area `coef · (G + λ g)(u,u)` that a small sphere lacks. -/
def areaErr (n : ℕ) (u : Fin d → ℝ) : ℝ :=
  ((W.ball n).a * -(W.ball n).kEff u + co (W.ball n) * (W.ball n).curvQuad u) / co (W.ball n)
/-- The `charge` error of cut `n` in frame `u`, per unit of the ball's weight: the charge the matter
takes, less `coef · (T(u,u) + X)`. -/
def chargeErr (n : ℕ) (u : Fin d → ℝ) : ℝ :=
  ((W.ball n).deltaK u - co (W.ball n) * (u ⬝ᵥ (W.T *ᵥ u) + (W.ball n).X)) / co (W.ball n)
/-- The waste `D + I` of cut `n` in frame `u`, per unit of the ball's weight. -/
def waste (n : ℕ) (u : Fin d → ℝ) : ℝ := ((W.ball n).remainder u + (W.ball n).corr u) / co (W.ball n)
/-- The error goes to zero in each rest frame. The rate may differ from frame to frame. -/
def Vanishes (f : ℕ → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ u, IsRestFrame u → Tendsto (fun n => f n u) atTop (𝓝 0)

/-- `η` is positive. -/
theorem η_pos : 0 < W.η := by rw [← W.η_eq 0]; exact div_pos (W.ball 0).E_pos (W.ball 0).a_pos
/-- `ħ` is positive. -/
theorem ħ_pos : 0 < W.ħ := by rw [← W.ħ_eq 0]; exact (W.ball 0).ħ_pos
/-- `α` is positive. -/
theorem α_pos : 0 < W.α := by
  have := W.η_pos; have := W.ħ_pos; have := Real.pi_pos
  simp only [α, Unification.Jacobson.newtonG]; positivity
/-- `G` is symmetric. -/
theorem G_symm : W.G.IsSymm := by rw [← W.G_eq 0]; exact (W.ball 0).einstein_symm
/-- `T` is symmetric. -/
theorem T_symm : W.T.IsSymm := by rw [← W.T_eq 0]; exact (W.ball 0).stress_symm

/-- **One identity, for every cut and every rest frame, with nothing assumed of the limit.** The
cut's cosmological value less `(G − α T)(u,u)` is a fixed combination of the three errors. -/
theorem identity (hd : 2 ≤ d) (n : ℕ) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    W.lam n - u ⬝ᵥ ((W.G - W.α • W.T) *ᵥ u) =
      -W.areaErr n u + W.η⁻¹ * W.waste n u - W.α * W.chargeErr n u := by
  have hc : 0 < co (W.ball n) := areaDeficitCoefficient_pos hd (W.ball n).ℓ_pos
  have hE := (W.ball n).E_pos
  have ha := (W.ball n).a_pos
  have hħ := W.ħ_pos
  have h := (W.ball n).kEff_equation u
  have hη : W.η = (W.ball n).E / (W.ball n).a := by rw [← W.η_eq n, SectorBall.η]
  have hq : (W.ball n).curvQuad u = u ⬝ᵥ (W.G *ᵥ u) - (W.ball n).referenceCurvature := by
    rw [SectorBall.curvQuad, W.G_eq, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      dotProduct_smul, restFrame_norm hu, smul_eq_mul]; ring
  have hα : W.α = 2 * Real.pi / W.ħ * W.η⁻¹ := by
    have hη0 := W.η_pos
    simp only [α, Unification.Jacobson.newtonG]; field_simp; ring
  rw [W.ħ_eq] at h
  have hk : (W.ball n).kEff u = (2 * Real.pi / W.ħ * (W.ball n).deltaK u -
      (W.ball n).remainder u - (W.ball n).corr u) / (W.ball n).E := by
    rw [eq_div_iff hE.ne']; linarith
  rw [lam, areaErr, waste, chargeErr, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, hq, hk, hα, hη]
  field_simp
  ring

/-- Einstein's equation at the point, `G + Λ g = α T`, with `Λ` the limit of the cuts' values. -/
def Einstein : Prop := ∃ Λ : ℝ, Tendsto W.lam atTop (𝓝 Λ) ∧ W.G + Λ • minkowskiMatrix d = W.α • W.T

/-- Where the equation holds, `(G − α T)(u,u) = Λ` in every rest frame. -/
theorem quad_of_eq {Λ : ℝ} (h : W.G + Λ • minkowskiMatrix d = W.α • W.T) {u : Fin d → ℝ}
    (hu : IsRestFrame u) : u ⬝ᵥ ((W.G - W.α • W.T) *ᵥ u) = Λ := by
  rw [show W.G - W.α • W.T = (-Λ) • minkowskiMatrix d by rw [← h, neg_smul]; abel,
    Matrix.smul_mulVec, dotProduct_smul, restFrame_norm hu, smul_eq_mul]; ring

/-- **Einstein's equation is exactly the statement that the three errors cancel in the limit.** -/
theorem einstein_iff (hd : 2 ≤ d) : W.Einstein ↔
    Vanishes fun n u => -W.areaErr n u + W.η⁻¹ * W.waste n u - W.α * W.chargeErr n u := by
  constructor
  · rintro ⟨Λ, hl, h⟩ u hu
    have := hl.sub_const Λ
    rw [sub_self] at this
    refine this.congr fun n => ?_
    show _ = -W.areaErr n u + W.η⁻¹ * W.waste n u - W.α * W.chargeErr n u
    rw [← W.identity hd n hu, W.quad_of_eq h hu]
  · intro hv
    have hl : ∀ u, IsRestFrame u → Tendsto W.lam atTop (𝓝 (u ⬝ᵥ ((W.G - W.α • W.T) *ᵥ u))) :=
      fun u hu => by
        rw [← tendsto_sub_nhds_zero_iff]
        exact (hv u hu).congr fun n => (W.identity hd n hu).symm
    set M' := W.G - W.α • W.T with hM
    have hMs : M'.IsSymm := by
      rw [hM, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, W.G_symm.eq, W.T_symm.eq]
    set Λ := basisVec (z0 hd) ⬝ᵥ (M' *ᵥ basisVec (z0 hd)) with hΛ
    have h0 := hl _ (isRestFrame_time hd)
    refine ⟨Λ, h0, ?_⟩
    set N := M' + Λ • minkowskiMatrix d with hN
    have hNs : N.IsSymm := by
      rw [hN, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hMs.eq,
        (minkowskiMatrix_isSymm d).eq]
    have hNq : ∀ u, IsRestFrame u → u ⬝ᵥ (N *ᵥ u) = 0 := by
      intro u hu
      rw [hN, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
        restFrame_norm hu, smul_eq_mul, tendsto_nhds_unique (hl u hu) h0]
      ring
    have hNb := symm_eq_smul_of_restFrame_bounded hd N hNs 0 fun u hu => by rw [hNq u hu, abs_zero]
    have h00 : N (z0 hd) (z0 hd) = 0 := by
      have := hNq _ (isRestFrame_time hd)
      rwa [basisVec_dotProduct_mulVec] at this
    rw [h00, neg_zero, zero_smul, hN, hM] at hNb
    rw [← sub_eq_zero, ← hNb]
    abel

/-- **`area`, `charge` and `spent` give Einstein's equation.** -/
theorem einstein (hd : 2 ≤ d) (area : Vanishes W.areaErr) (charge : Vanishes W.chargeErr)
    (spent : Vanishes W.waste) : W.Einstein := by
  rw [W.einstein_iff hd]
  intro u hu
  simpa using (((area u hu).neg.add ((spent u hu).const_mul W.η⁻¹)).sub
    ((charge u hu).const_mul W.α))

/-- **Given `charge` and `spent`, `area` is equivalent to Einstein's equation.** -/
theorem area_iff_einstein (hd : 2 ≤ d) (charge : Vanishes W.chargeErr) (spent : Vanishes W.waste) :
    Vanishes W.areaErr ↔ W.Einstein := by
  refine ⟨fun a => W.einstein hd a charge spent, fun h u hu => ?_⟩
  have h1 := (W.einstein_iff hd).mp h u hu
  have := ((((spent u hu).const_mul W.η⁻¹)).sub ((charge u hu).const_mul W.α)).sub h1
  simp only [mul_zero, sub_zero] at this
  exact this.congr fun n => by ring

/-- **Given `area` and `spent`, `charge` is equivalent to Einstein's equation.** -/
theorem charge_iff_einstein (hd : 2 ≤ d) (area : Vanishes W.areaErr) (spent : Vanishes W.waste) :
    Vanishes W.chargeErr ↔ W.Einstein := by
  refine ⟨fun a => W.einstein hd area a spent, fun h u hu => ?_⟩
  have h1 := (W.einstein_iff hd).mp h u hu
  have := (((((spent u hu).const_mul W.η⁻¹)).sub (area u hu)).sub h1).const_mul W.α⁻¹
  simp only [mul_zero, sub_zero] at this
  exact this.congr fun n => by have := W.α_pos.ne'; field_simp; ring

/-- **Given `area` and `charge`, `spent` is equivalent to Einstein's equation.** -/
theorem spent_iff_einstein (hd : 2 ≤ d) (area : Vanishes W.areaErr) (charge : Vanishes W.chargeErr) :
    Vanishes W.waste ↔ W.Einstein := by
  refine ⟨fun a => W.einstein hd area charge a, fun h u hu => ?_⟩
  have h1 := (W.einstein_iff hd).mp h u hu
  have := ((h1.add (area u hu)).add ((charge u hu).const_mul W.α)).const_mul W.η
  simp only [mul_zero, add_zero] at this
  exact this.congr fun n => by have := W.η_pos.ne'; field_simp; ring

/-! ### What `spent` gives -/

/-- Under `spent`, in each rest frame and per unit of the ball's weight, the modular energy the
matter takes tends to what the links lose, and the correlation left between links and matter tends
to zero. -/
theorem spent_gives (hd : 2 ≤ d) (spent : Vanishes W.waste) :
    Vanishes (fun n u => (2 * Real.pi / (W.ball n).ħ * (W.ball n).deltaK u -
      -(W.ball n).deltaS_links u) / co (W.ball n)) ∧
    Vanishes (fun n u => (W.ball n).corr u / co (W.ball n)) := by
  have hc : ∀ n, 0 < co (W.ball n) := fun n => areaDeficitCoefficient_pos hd (W.ball n).ℓ_pos
  refine ⟨fun u hu => (spent u hu).congr fun n => ?_, fun u hu => ?_⟩
  · rw [waste]; congr 1; linarith [(heat (W.ball n) u).2.1]
  · refine squeeze_zero (fun n => div_nonneg (corr_nonneg_all _ u) (hc n).le)
      (fun n => ?_) (spent u hu)
    exact div_le_div_of_nonneg_right (by linarith [(W.ball n).remainder_nonneg u]) (hc n).le

/-! ### No single cut is enough -/

/-- If `T` is not a multiple of the metric, a single cut misses `charge` by as much as you like in
some rest frame. -/
theorem no_cut_charge (hd : 2 ≤ d) (hT : ¬ ∃ c : ℝ, W.T = c • minkowskiMatrix d) (n : ℕ) (C : ℝ) :
    ∃ u, IsRestFrame u ∧ C < |W.chargeErr n u| := by
  by_contra hno
  push Not at hno
  apply hT
  have hc : 0 < co (W.ball n) := areaDeficitCoefficient_pos hd (W.ball n).ℓ_pos
  set B := W.ball n
  set K := ∑ i, ∑ j, ‖B.modular.boost j i‖
  refine ⟨_, symm_eq_smul_of_restFrame_bounded hd W.T W.T_symm (2 * K / co B + C + |B.X|)
    fun u hu => ?_⟩
  have hb : |B.deltaK u| ≤ 2 * K := by
    have h1 := CutStationarity.charge_bound (margM (B.σJ u)) B.modular.boost
    have h2 := CutStationarity.charge_bound B.ρ B.modular.boost
    calc _ ≤ |boostCharge B.modular (margM (B.σJ u))| + |boostCharge B.modular B.ρ| := abs_sub _ _
      _ ≤ 2 * K := by simp only [boostCharge]; linarith
  have e : u ⬝ᵥ (W.T *ᵥ u) = B.deltaK u / co B - W.chargeErr n u - B.X := by
    have : W.chargeErr n u = (B.deltaK u - co B * (u ⬝ᵥ (W.T *ᵥ u) + B.X)) / co B := rfl
    rw [this]; field_simp; ring
  have h3 : |B.deltaK u / co B| ≤ 2 * K / co B := by
    rw [abs_div, abs_of_pos hc]; exact div_le_div_of_nonneg_right hb hc.le
  rw [e]
  calc _ ≤ |B.deltaK u / co B - W.chargeErr n u| + |B.X| := abs_sub _ _
    _ ≤ |B.deltaK u / co B| + |W.chargeErr n u| + |B.X| := by gcongr; exact abs_sub _ _
    _ ≤ _ := by linarith [hno u hu]

/-- If `G` is not a multiple of the metric, a single cut misses `area` by as much as you like in
some rest frame. -/
theorem no_cut_area (hd : 2 ≤ d) (hG : ¬ ∃ c : ℝ, W.G = c • minkowskiMatrix d) (n : ℕ) (C : ℝ) :
    ∃ u, IsRestFrame u ∧ C < |W.areaErr n u| := by
  by_contra hno
  push Not at hno
  apply hG
  have hc : 0 < co (W.ball n) := areaDeficitCoefficient_pos hd (W.ball n).ℓ_pos
  set B := W.ball n
  set L := 2 * Real.log (Fintype.card (A n))
  have hS : ∀ u, |B.deltaS_links u| ≤ L := fun u => by
    have h1 := HorizonForced.entropy_le_forced (margL (B.σJ u))
    have h2 := HorizonForced.entropy_le_forced B.ρL
    have h3 := EntanglementSharedStructure.vonNeumannEntropy_nonneg (margL (B.σJ u))
    have h4 := EntanglementSharedStructure.vonNeumannEntropy_nonneg B.ρL
    rw [SectorBall.deltaS_links, abs_le]; constructor <;> simp only [L] <;> linarith
  refine ⟨_, symm_eq_smul_of_restFrame_bounded hd W.G W.G_symm
    (C + B.a / B.E * L / co B + |B.referenceCurvature|) fun u hu => ?_⟩
  have hq : B.curvQuad u = u ⬝ᵥ (W.G *ᵥ u) - B.referenceCurvature := by
    rw [SectorBall.curvQuad, W.G_eq, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      dotProduct_smul, restFrame_norm hu, smul_eq_mul]; ring
  have hE := B.E_pos
  have ha := B.a_pos
  have e : u ⬝ᵥ (W.G *ᵥ u) = W.areaErr n u - B.a / B.E * B.deltaS_links u / co B +
      B.referenceCurvature := by
    have : W.areaErr n u = (B.a * -B.kEff u + co B * B.curvQuad u) / co B := rfl
    rw [this, hq, SectorBall.kEff]; field_simp; ring
  have h5 : |B.a / B.E * B.deltaS_links u / co B| ≤ B.a / B.E * L / co B := by
    rw [abs_div, abs_of_pos hc, abs_mul, abs_of_pos (div_pos ha hE)]
    have := hS u; gcongr
  rw [e]
  calc _ ≤ |W.areaErr n u - B.a / B.E * B.deltaS_links u / co B| + |B.referenceCurvature| :=
        abs_add_le _ _
    _ ≤ |W.areaErr n u| + |B.a / B.E * B.deltaS_links u / co B| + |B.referenceCurvature| := by
        gcongr; exact abs_sub _ _
    _ ≤ _ := by linarith [hno u hu]

/-! ### One side -/

/-- Where the equation holds, every cut's cosmological value lies above `Λ`, up to its `area` and
`charge` errors. The waste pushes it one way only. -/
theorem one_side (hd : 2 ≤ d) {Λ : ℝ} (h : W.G + Λ • minkowskiMatrix d = W.α • W.T) (n : ℕ)
    {u : Fin d → ℝ} (hu : IsRestFrame u) :
    Λ - W.areaErr n u - W.α * W.chargeErr n u ≤ W.lam n := by
  have hc : 0 < co (W.ball n) := areaDeficitCoefficient_pos hd (W.ball n).ℓ_pos
  have h1 := W.identity hd n hu
  rw [W.quad_of_eq h hu] at h1
  have h2 : 0 ≤ W.η⁻¹ * W.waste n u := mul_nonneg (inv_nonneg.mpr W.η_pos.le)
    (div_nonneg (add_nonneg ((W.ball n).remainder_nonneg u)
      (corr_nonneg_all _ u)) hc.le)
  linarith
end Cuts
end Limits

section Slices
variable {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
  [∀ n, Nonempty (A n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
  (B : ∀ n, SectorBall 4 (A n) (M n))

/-- The area the links gain is their entropy change over `η`. The entanglement of one link drops
out. -/
theorem E_drops {d : ℕ} {A M : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype M] [DecidableEq M]
    (B : SectorBall d A M) (u : Fin d → ℝ) : B.a * -B.kEff u = B.deltaS_links u / B.η := by
  have := B.E_pos.ne'; have := B.a_pos.ne'
  rw [SectorBall.kEff, SectorBall.η]; field_simp

/-- **Links count area**, to within `τ`. The links' entropy change over `η` is the difference in
area between two small spheres that hold the ball's flat volume, one in a slice of scalar curvature
`R` and one in a slice of constant curvature `K'`. Area and volume are taken to second order in the
radius. -/
def LossIsArea {A M : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype M] [DecidableEq M]
    (B : SectorBall 4 A M) (R K' τ : ℝ) (u : Fin 4 → ℝ) : Prop :=
  ∃ r r', 0 ≤ r ∧ r ≤ 2 * B.ℓ ∧ polyVolume (R / 6) r = polyVolume 0 B.ℓ ∧
    0 ≤ r' ∧ r' ≤ 2 * B.ℓ ∧ polyVolume K' r' = polyVolume 0 B.ℓ ∧
    |B.deltaS_links u / B.η - (polyArea (R / 6) r - polyArea K' r')| ≤ τ

/-- **`area` from `LossIsArea`, for `d = 4`.** Let `G` be the Einstein tensor of a curvature `P` at
the point, let the reference curvature be `3K'`, and let the balls shrink. If from some cut on
`LossIsArea` holds for the slice of frame `u`, to within a `τ` that vanishes per unit of the ball's
weight, then the `area` error vanishes in that frame. -/
theorem area_of_slices (P : PointCurvature 4) (K' : ℝ) (hG : ∀ n, (B n).einstein = P.einstein)
    (hlam : ∀ n, (B n).referenceCurvature = 3 * K') (τ : ℕ → ℝ)
    (hℓ : Tendsto (fun n => (B n).ℓ) atTop (𝓝 0))
    (hτ : Tendsto (fun n => τ n / co (B n)) atTop (𝓝 0)) {u : Fin 4 → ℝ} (hu : IsRestFrame u)
    (h : ∀ᶠ n in atTop, LossIsArea (B n) (sliceScalar P u) K' (τ n) u) :
    Tendsto (fun n => ((B n).a * -(B n).kEff u + co (B n) * (B n).curvQuad u) / co (B n))
      atTop (𝓝 0) := by
  set R := sliceScalar P u
  have hsq : Tendsto (fun n => (B n).ℓ ^ 2) atTop (𝓝 0) := by simpa using hℓ.pow 2
  have hwin : ∀ c : ℝ, ∀ᶠ n in atTop, 16 * |c| * (B n).ℓ ^ 2 ≤ 1 := fun c => by
    have : Tendsto (fun n => 16 * |c| * (B n).ℓ ^ 2) atTop (𝓝 0) := by
      simpa using hsq.const_mul (16 * |c|)
    exact this.eventually (ge_mem_nhds (by norm_num))
  have hb : Tendsto (fun n => τ n / co (B n) +
      9 / 2 * (((R / 6) ^ 2 + K' ^ 2) * (B n).ℓ ^ 2)) atTop (𝓝 0) := by
    simpa using hτ.add (hsq.const_mul ((R / 6) ^ 2 + K' ^ 2) |>.const_mul (9 / 2))
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hwin (R / 6), hwin K', h] with n hK hK' ⟨r, r', h1, h2, h3, h4, h5, h6, h7⟩
  have hcoef : 0 < co (B n) := areaDeficitCoefficient_pos (by norm_num) (B n).ℓ_pos
  have g1 := poly_deficit_bound (B n).ℓ_pos hK h1 h2 h3
  have g2 := poly_deficit_bound (B n).ℓ_pos hK' h4 h5 h6
  have hq : (B n).curvQuad u = R / 2 - 3 * K' := by
    rw [SectorBall.curvQuad, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      dotProduct_smul, restFrame_norm hu, smul_eq_mul, hlam n, hG n,
      show R = sliceScalar P u from rfl, gauss_scalar P hu.1]; ring
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hcoef, E_drops, hq, div_le_iff₀ hcoef, add_mul,
    div_mul_cancel₀ _ hcoef.ne']
  have e : 9 / 2 * (((R / 6) ^ 2 + K' ^ 2) * (B n).ℓ ^ 2) * co (B n) =
      6 * Real.pi / 5 * ((R / 6) ^ 2 * (B n).ℓ ^ 6) + 6 * Real.pi / 5 * (K' ^ 2 * (B n).ℓ ^ 6) := by
    rw [show co (B n) = _ from Unification.Geometry.SmallBall.areaDeficitCoefficient_four _]
    ring
  rw [e]
  rw [abs_le] at *
  constructor <;> nlinarith [g1.1, g1.2, g2.1, g2.2, h7.1, h7.2]

end Slices

namespace Cuts
section Keep
variable {d : ℕ} {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
  [∀ n, Nonempty (A n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)] (W : Cuts d A M)

/-- Given `area`, if `G` is not a multiple of the metric, the links' room `ln |A_n|` per unit of the
ball's weight goes to infinity. -/
theorem capacity_tendsto (hd : 2 ≤ d) (hG : ¬ ∃ c : ℝ, W.G = c • minkowskiMatrix d)
    (area : Vanishes W.areaErr) :
    Tendsto (fun n => Real.log (Fintype.card (A n)) / co (W.ball n)) atTop atTop := by
  rw [tendsto_atTop]
  intro K
  set e := basisVec (z0 hd)
  set g0 := e ⬝ᵥ (W.G *ᵥ e)
  obtain ⟨u, hu, hbig⟩ := unbounded_of_not_smul hd W.G W.G_symm hG (2 + |g0| + 2 * |K| / W.η)
  have hη := W.η_pos
  filter_upwards [(area u hu).eventually (Metric.ball_mem_nhds 0 one_pos),
    (area e (isRestFrame_time hd)).eventually (Metric.ball_mem_nhds 0 one_pos)] with n h1 h0
  rw [Real.dist_eq, sub_zero] at h1 h0
  set B := W.ball n
  have hc : 0 < co B := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hS : ∀ v, |B.deltaS_links v| ≤ Real.log (Fintype.card (A n)) := fun v => by
    have a1 := HorizonForced.entropy_le_forced (margL (B.σJ v))
    have a2 := HorizonForced.entropy_le_forced B.ρL
    have a3 := EntanglementSharedStructure.vonNeumannEntropy_nonneg (margL (B.σJ v))
    have a4 := EntanglementSharedStructure.vonNeumannEntropy_nonneg B.ρL
    rw [SectorBall.deltaS_links, abs_le]; constructor <;> linarith
  have key : ∀ v, IsRestFrame v → W.areaErr n v =
      B.deltaS_links v / co B / W.η + (v ⬝ᵥ (W.G *ᵥ v) - B.referenceCurvature) := fun v hv => by
    have hq : B.curvQuad v = v ⬝ᵥ (W.G *ᵥ v) - B.referenceCurvature := by
      rw [SectorBall.curvQuad, W.G_eq, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
        dotProduct_smul, restFrame_norm hv, smul_eq_mul]; ring
    have : W.areaErr n v = (B.a * -B.kEff v + co B * B.curvQuad v) / co B := rfl
    rw [this, E_drops, hq, W.η_eq n]; field_simp
  rw [key u hu] at h1
  rw [key e (isRestFrame_time hd)] at h0
  set L := Real.log (Fintype.card (A n)) / co B
  have hL : ∀ v, |B.deltaS_links v / co B / W.η| ≤ L / W.η := fun v => by
    rw [abs_div, abs_div, abs_of_pos hc, abs_of_pos hη]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hS v) hc.le) hη.le
  have a := hL u
  have b := hL e
  have hfin : 2 * |K| / W.η < 2 * (L / W.η) := by
    rw [abs_lt] at h1 h0
    rw [abs_le] at a b
    have g1 := le_abs_self g0
    have g2 := neg_abs_le g0
    rcases abs_cases (u ⬝ᵥ (W.G *ᵥ u)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hbig <;>
      simp only [g0] at * <;> linarith [h1.1, h1.2, h0.1, h0.2, a.1, a.2, b.1, b.2]
  have : |K| < L := by
    rw [mul_div_assoc, mul_lt_mul_iff_right₀ two_pos, div_lt_div_iff_of_pos_right hη] at hfin
    exact hfin
  exact (le_abs_self K).trans this.le

/-- If in one frame the charge per unit of weight stays above some `q₀ > 0` and the waste is at
least a fixed fraction of the charge, `spent` fails. -/
theorem not_fixed_fraction (hd : 2 ≤ d) {u : Fin d → ℝ} (hu : IsRestFrame u) {c q₀ : ℝ}
    (hc : 0 < c) (hq₀ : 0 < q₀) (hq : ∀ᶠ n in atTop, q₀ * co (W.ball n) ≤ (W.ball n).deltaK u)
    (hD : ∀ᶠ n in atTop, c * (W.ball n).deltaK u ≤ (W.ball n).remainder u + (W.ball n).corr u) :
    ¬ Vanishes W.waste := fun hs => by
  obtain ⟨n, h1, h2, h3⟩ := (((hs u hu).eventually (gt_mem_nhds (mul_pos hc hq₀))).and
    (hq.and hD)).exists
  have hco : 0 < co (W.ball n) := areaDeficitCoefficient_pos hd (W.ball n).ℓ_pos
  rw [waste, div_lt_iff₀ hco] at h1
  nlinarith [mul_le_mul_of_nonneg_left h2 hc.le]
end Keep
end Cuts

/-! ## The rate of time -/
section Order
variable {n : ℕ}

/-- The trace against the Minkowski metric, `tr_g M = Σ_a g^{aa} M_aa = −M₀₀ + Σᵢ Mᵢᵢ`. -/
def trG (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : ℝ :=
  ∑ a, minkowskiMatrix (n + 1) a a * M a a

/-- The trace is minus the time entry plus the space entries. -/
theorem trG_eq (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    trG M = -M 0 0 + ∑ i : Fin n, M i.succ i.succ := by
  simp [trG, Fin.sum_univ_succ, minkowskiMatrix]

/-- The trace-reversed time–time component of Einstein's equation, with the cuts' own `Λ`. -/
theorem order_face {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    [∀ n, Nonempty (A n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)] (W : Cuts (n+1) A M) (h : W.Einstein) : ∃ Λ : ℝ, Tendsto W.lam atTop (𝓝 Λ) ∧
    ((n + 1 : ℕ) - 2 : ℝ) * W.G 0 0 + trG W.G =
      W.α * (((n + 1 : ℕ) - 2 : ℝ) * W.T 0 0 + trG W.T) - 2 * Λ := by
  obtain ⟨Λ, hl, hE⟩ := h
  refine ⟨Λ, hl, ?_⟩
  have hab : ∀ a b, W.G a b = W.α * W.T a b - Λ * minkowskiMatrix (n + 1) a b := fun a b => by
    have := congrFun (congrFun hE a) b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
    linarith
  have h00 : W.G 0 0 = W.α * W.T 0 0 + Λ := by rw [hab]; simp [minkowskiMatrix]
  have hii : ∀ i : Fin n, W.G i.succ i.succ = W.α * W.T i.succ i.succ - Λ := fun i => by
    rw [hab]; simp [minkowskiMatrix]
  rw [trG_eq, trG_eq, h00, Finset.sum_congr rfl fun i _ => hii i,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

open Unification.Geometry
open Unification.Geometry.StaticRicci (staticOf ev_g)
open Unification.Geometry.StaticEinstein (lapse lap lapse_equation lapse_pos)

/-- The orthonormal frame scale of `staticOf U` at a point: `diag(N, 1, …, 1)`. -/
def frameScale (N : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  diagonal (Fin.cons N fun _ => 1)

/-- **THEOREM**. At `p`, `g = diag(N, 1, …) η diag(N, 1, …)`, `N = e^U`: the static metric's
components are the Minkowski metric in the frame `e₀/N, eᵢ`. -/
theorem g_frame (U : Scalar (n + 1)) (p : Vec (n + 1)) :
    atPoint p (staticOf U).g =
      frameScale (ev p (lapse U)) * minkowskiMatrix (n + 1) * frameScale (ev p (lapse U)) := by
  have hN := Unification.Geometry.StaticEinstein.exp_two (U := U) p
  ext a b
  rw [frameScale, minkowskiMatrix, diagonal_mul_diagonal, diagonal_mul_diagonal]
  show ev p ((staticOf U).g a b) = _
  rw [ev_g]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
  · simp [Unification.Geometry.ConformalFRW.δ, hN]; ring
  · simp [Unification.Geometry.ConformalFRW.δ, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]
  · simp [Unification.Geometry.ConformalFRW.δ, Fin.succ_ne_zero]
  · by_cases hij : i = j
    · subst hij; simp [Unification.Geometry.ConformalFRW.δ, Fin.succ_ne_zero]
    · simp [Unification.Geometry.ConformalFRW.δ, Fin.succ_ne_zero, hij]

/-- Entry `(a, b)` of a matrix read through the frame scale. -/
theorem frame_entry (N : ℝ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (a b : Fin (n + 1)) :
    (frameScale N * M * frameScale N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) a b =
      (Fin.cons N (fun _ => 1) : Fin (n + 1) → ℝ) a * M a b *
        (Fin.cons N (fun _ => 1) : Fin (n + 1) → ℝ) b := by
  rw [frameScale, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- **The rate of time in a static metric.** If `G` and `T` are the frame components at `p` of the
Einstein tensor and of a stress `Tc` of a static metric with flat slices, the lapse equation holds
at `p` with the cuts' own `Λ`. -/
theorem static_order_face {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    [∀ n, Nonempty (A n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)] (W : Cuts (n + 1) A M)
    (h : W.Einstein) {U : Scalar (n + 1)} (hU0 : D 0 U = 0)
    (p : Vec (n + 1)) (Tc : Tensor (n + 1))
    (hG : atPoint p (ricci (staticOf U)) -
        ((1 / 2 : ℝ) * ev p (scalarCurvature (staticOf U))) • atPoint p (staticOf U).g =
          frameScale (ev p (lapse U)) * W.G * frameScale (ev p (lapse U)))
    (hT : atPoint p Tc = frameScale (ev p (lapse U)) * W.T * frameScale (ev p (lapse U))) :
    ∃ Λ : ℝ, Tendsto W.lam atTop (𝓝 Λ) ∧
      ((n : ℝ) - 1) * lap (lapse U) p = ev p (lapse U) *
        (W.α * (((n : ℝ) - 2) * (ev p (Tc 0 0) / ev p (lapse U) ^ 2) +
          ∑ i : Fin n, ev p (Tc i.succ i.succ)) - 2 * Λ) := by
  obtain ⟨Λ, hl, hE⟩ := h
  refine ⟨Λ, hl, lapse_equation hU0 ?_⟩
  set Sc := frameScale (n := n) (ev p (lapse U))
  rw [hG, g_frame U p, hT]
  calc Sc * W.G * Sc + Λ • (Sc * minkowskiMatrix (n + 1) * Sc)
      = Sc * (W.G + Λ • minkowskiMatrix (n + 1)) * Sc := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = W.α • (Sc * W.T * Sc) := by
        rw [hE, Matrix.mul_smul, Matrix.smul_mul]

end Order

section Dust
/-- Dust at rest: `T₀₀ = 1` and every other entry zero. -/
def dust (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := diagonal fun i => if i.val = 0 then 1 else 0

/-- Dust is symmetric. -/
theorem dust_symm (d : ℕ) : (dust d).IsSymm := by
  rw [dust, Matrix.IsSymm, diagonal_transpose]

/-- **THEOREM**. Dust is not a multiple of the metric. -/
theorem dust_not_vacuum (hd : 2 ≤ d) : ¬ ∃ c : ℝ, dust d = c • minkowskiMatrix d := by
  rintro ⟨c, hc⟩
  have h0 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨0, by omega⟩
  have h1 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨1, by omega⟩
  simp [dust, minkowskiMatrix] at h0 h1
  linarith

end Dust

end
end Unification.RegistrationCore.Whole

import Unification.RegistrationHeat.WholeField
import Unification.RegistrationHeat.LinkHamiltonian
import Unification.RegistrationHeat.FoldThermo

/-!
# What the assumptions say at one point, and a universe of dust made of prime oscillators (a consistency check only)

**Given.** Links and matter are two copies of one finite system, the matter at coldness `β` and the links a little hotter. In
each frame the two copies trade places with some weight (`TwoCopies.part`). That conserves energy.

**Proved.**
* `Whole.whole_iff`: at a single point a whole that meets the assumptions can be found exactly when Einstein's equation holds
  and no rest frame sees negative energy. Its matter can be the oscillators of any finite set of primes, at any coldness
  (premise 4).
* `Whole.dust_universe`: the assumptions of `field_equation_of_links` hold together at every point of a chart, for the dust of
  Einstein's static universe. The dust is no multiple of the metric (`dust_not_smul`).

**Not shown.** The example is fitted. Its metric is chosen beforehand, the size of each ball is chosen to match the heat of a
full trade, and the exchange of each frame is chosen to move the heat that frame asks for. It shows that the assumptions can
hold together. It is no evidence that they do. That the links are a second copy of the matter is a choice too.
-/

namespace Unification.RegistrationCore.Whole

open Matrix Filter Topology MeasurementAsErasure ModularFlow EntropyFirstLaw FoldThermo
open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix minkowskiMatrix_isSymm)
open scoped Kronecker

noncomputable section

namespace TwoCopies

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two copies trade places. -/
def swap (ι : Type*) [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ := Matrix.of fun x y => if x.swap = y then 1 else 0

theorem swap_kron (P Q : Matrix ι ι ℂ) : swap ι * (P ⊗ₖ Q) = (Q ⊗ₖ P) * swap ι := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp [swap, Matrix.mul_apply, Fintype.sum_prod_type, Prod.ext_iff, ite_and, mul_comm]

theorem swap_swap : swap ι * swap ι = 1 := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp [swap, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Prod.ext_iff, ite_and]
  split_ifs <;> rfl

omit [Fintype ι] in
theorem swap_star : (swap ι)ᴴ = swap ι := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp [swap, Prod.ext_iff, and_comm, eq_comm]

/-- The trade made with weight `s`. -/
def part (ι : Type*) [Fintype ι] [DecidableEq ι] (s : ℝ) : Matrix (ι × ι) (ι × ι) ℂ :=
  ((Real.sqrt (1 - s) : ℝ) : ℂ) • 1 + (Complex.I * (Real.sqrt s : ℝ)) • swap ι

theorem part_star (s : ℝ) : (part ι s)ᴴ =
    ((Real.sqrt (1 - s) : ℝ) : ℂ) • 1 - (Complex.I * (Real.sqrt s : ℝ)) • swap ι := by
  simp [part, conjTranspose_smul, swap_star, sub_eq_add_neg]

theorem part_unitary {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : (part ι s)ᴴ * part ι s = 1 := by
  rw [part_star, part]
  calc _ = (((Real.sqrt (1 - s) * Real.sqrt (1 - s) : ℝ) : ℂ) - Complex.I * Complex.I *
        ((Real.sqrt s * Real.sqrt s : ℝ) : ℂ)) • (1 : Matrix (ι × ι) (ι × ι) ℂ) := by
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          swap_swap]
        push_cast
        module
    _ = 1 := by
        rw [Real.mul_self_sqrt (sub_nonneg.mpr h1), Real.mul_self_sqrt h0, Complex.I_mul_I]
        push_cast
        simp

/-- For a reading `K` that commutes with the start `X`, a trade of weight `s` counts the full trade with weight `s` and
no trade with weight `1 - s`. -/
theorem part_trace {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {X K : Matrix (ι × ι) (ι × ι) ℂ} (h : X * K = K * X) :
    (part ι s * X * (part ι s)ᴴ * K).trace =
      ((1 - s : ℝ) : ℂ) * (X * K).trace + (s : ℂ) * (X * (swap ι * K * swap ι)).trace := by
  have e1 : (swap ι * X * K).trace = (X * swap ι * K).trace := by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  have e2 : (swap ι * X * swap ι * K).trace = (X * (swap ι * K * swap ι)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
  have a : ((Real.sqrt (1 - s) : ℝ) : ℂ) * ((Real.sqrt (1 - s) : ℝ) : ℂ) = ((1 - s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr h1)]
  have b : ((Real.sqrt s : ℝ) : ℂ) * ((Real.sqrt s : ℝ) : ℂ) = (s : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  rw [part_star, part]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, trace_add, trace_sub, trace_smul, smul_eq_mul, e1, e2, ← a, ← b]
  linear_combination (-(((Real.sqrt s : ℝ) : ℂ) * ((Real.sqrt s : ℝ) : ℂ) * (X * (swap ι * K * swap ι)).trace)) *
    Complex.I_mul_I

variable [Nonempty ι]

/-- Links and matter are two copies of the system with energies `E`, the matter at coldness `β` and the links at `r β`.
In frame `u` they trade places with weight `s u`. -/
def twinBall {d : ℕ} (E : ι → ℝ) (β r : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (s : (Fin d → ℝ) → Set.Icc (0 : ℝ) 1) : Ball d ι ι where
  ℓ := ℓ
  ℓ_pos := hℓ
  ρL := gibbs E (r * β)
  ρL_faithful := gibbs_faithful _ _
  ρ := gibbs E β
  faithful := gibbs_faithful _ _
  U u := part ι (s u)
  U_unitary u := part_unitary (s u).2.1 (s u).2.2

variable {d : ℕ} (E : ι → ℝ) (β r : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (s : (Fin d → ℝ) → Set.Icc (0 : ℝ) 1)

theorem twinBall_conserves : (twinBall E β r hℓ s).Conserves r := by
  refine Ball.conserves_of_commute fun u => ?_
  show Commute (part ι (s u)) (modHam (gibbs E (r * β)) ⊗ₖ 1 + (r : ℂ) • (1 ⊗ₖ modHam (gibbs E β)))
  have hS : Commute (swap ι) (ham E ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ ham E) := by
    rw [Commute, SemiconjBy, Matrix.mul_add, Matrix.add_mul, swap_kron, swap_kron, add_comm]
  have e : modHam (gibbs E (r * β)) ⊗ₖ (1 : Matrix ι ι ℂ) + (r : ℂ) • ((1 : Matrix ι ι ℂ) ⊗ₖ modHam (gibbs E β)) =
      ((r * β : ℝ) : ℂ) • (ham E ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ ham E) +
        ((Real.log (partition E (r * β)) + r * Real.log (partition E β) : ℝ) : ℂ) • 1 := by
    rw [modHam_gibbs, modHam_gibbs]
    simp only [add_kronecker, kronecker_add, smul_kronecker, kronecker_smul, one_kronecker_one]
    push_cast
    module
  rw [e]
  exact ((Commute.one_left _).smul_left _).add_left
    (((hS.smul_right _).add_right ((Commute.one_right _).smul_right _)).smul_left _)

/-- The heat of the full trade. -/
def gap : ℝ := modEnergy (gibbs E β) (gibbs E (r * β)) - modEnergy (gibbs E β) (gibbs E β)

theorem twinBall_heat (u : Fin d → ℝ) : (twinBall E β r hℓ s).heat u = (s u : ℝ) * gap E β r := by
  set ρ := gibbs E β
  set ρL := gibbs E (r * β)
  have key : (((twinBall E β r hℓ s).matter u).mat * modHam ρ).trace =
      ((1 - s u : ℝ) : ℂ) * (ρ.mat * modHam ρ).trace + ((s u : ℝ) : ℂ) * (ρL.mat * modHam ρ).trace := by
    refine (PageCurve.partialTraceLeft_mul_trace _ _).trans ?_
    show (part ι (s u) * (ρL.mat ⊗ₖ ρ.mat) * (part ι (s u))ᴴ * _).trace = _
    rw [part_trace (s u).2.1 (s u).2.2, swap_kron, Matrix.mul_assoc, swap_swap, Matrix.mul_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, trace_kronecker, trace_kronecker, Matrix.mul_one, Matrix.mul_one, ρL.trace_eq_one,
      ρ.trace_eq_one, one_mul, mul_one]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, CutStationarity.modHam_commute, Matrix.mul_one, Matrix.one_mul]
  have := congrArg Complex.re key
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at this
  show modEnergy ρ _ - modEnergy ρ ρ = _ * (modEnergy ρ ρL - modEnergy ρ ρ)
  unfold modEnergy
  rw [this]; ring

/-- Heat goes from hot to cold. -/
theorem gap_pos (hE : ∃ c e, E c ≠ E e) (hβ : 0 < β) (hr : r < 1) : 0 < gap E β r := by
  have h1 := first_law (gibbs E β) (gibbs E (r * β))
  have h2 := first_law (gibbs E (r * β)) (gibbs E β)
  have h3 := relEnt_nonneg (gibbs_faithful E β) (gibbs E (r * β))
  have h4 : 0 < quantumRelEnt (gibbs E β) (gibbs E (r * β)) := by
    obtain ⟨h0, h⟩ := quantumRelEnt_nonneg_and_eq_zero_iff (ker_of_faithful (gibbs_faithful E (r * β)) (gibbs E β))
    refine lt_of_le_of_ne h0 fun h' => ?_
    obtain ⟨c, e, hce⟩ := hE
    have hp : ∀ c, Real.log (prob E β c) = Real.log (prob E (r * β) c) := fun c => by
      have := congrFun (congrFun (congrArg DensityMatrix.mat (h.mp h'.symm)) c) c
      simp only [gibbs, diagonal_apply_eq] at this
      rw [Complex.ofReal_injective this]
    have hc := hp c
    have he := hp e
    rw [log_prob, log_prob] at hc he
    have : (1 - r) * β * (E c - E e) = 0 := by linarith
    exact hce (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_pos (sub_pos.mpr hr) hβ).ne'))
  have h5 : modEnergy (gibbs E (r * β)) (gibbs E β) - modEnergy (gibbs E (r * β)) (gibbs E (r * β)) =
      -(r * gap E β r) := by
    rw [gap, modEnergy_gibbs, modEnergy_gibbs, modEnergy_gibbs, modEnergy_gibbs]; ring
  refine (mul_pos_iff_of_pos_left (sub_pos.mpr hr)).mp ?_
  have : gap E β r = modEnergy (gibbs E β) (gibbs E (r * β)) - modEnergy (gibbs E β) (gibbs E β) := rfl
  linarith

/-- The heat of the full trade is bounded, whatever the ratio. -/
theorem gap_bounded : ∃ K, ∀ r, gap E β r ≤ K :=
  ⟨_, fun r => (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add
    (CutStationarity.charge_bound (gibbs E (r * β)) (modHam (gibbs E β)))
    (CutStationarity.charge_bound (gibbs E β) (modHam (gibbs E β)))))⟩

/-- A ball of any weight, small if the weight is small. -/
theorem exists_weight (hd : 2 ≤ d) : ∃ size : ℝ → ℝ, Tendsto size (𝓝 0) (𝓝 0) ∧
    ∀ x, 0 < x → 0 < size x ∧ areaDeficitCoefficient d (size x) = x := by
  have hc := areaDeficitCoefficient_pos hd one_pos
  have hd0 : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  refine ⟨fun x => (x / areaDeficitCoefficient d 1) ^ ((d : ℝ)⁻¹), ?_, fun x hx => ⟨by positivity, ?_⟩⟩
  · exact ((continuous_id.div_const _).rpow_const fun _ => Or.inr hd0.le).tendsto' 0 0 (by
      rw [id, zero_div, Real.zero_rpow hd0.ne'])
  · have e : ∀ ℓ, areaDeficitCoefficient d ℓ = areaDeficitCoefficient d 1 * ℓ ^ d := fun ℓ => by
      unfold areaDeficitCoefficient; ring
    rw [e, Real.rpow_inv_natCast_pow (by positivity) (by omega), mul_div_cancel₀ _ hc.ne']

end TwoCopies

open TwoCopies

/-- **What the assumptions say at one point.** A whole that meets both, whose heat `T` gives and whose links are the hotter
side, can be found exactly when Einstein's equation holds and no rest frame sees negative energy. Its balls shrink to the
point, and its matter can be the oscillators of any finite set of primes, at any coldness. -/
theorem whole_iff {d : ℕ} (hd : 2 ≤ d) {S : Finset Nat.Primes} (hS : S.Nonempty) {N : ℕ} (hN : 1 ≤ N) {β : ℝ}
    (hβ : 0 < β) {G T : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsSymm) {ħ η Λ : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    (∃ W : Whole d (fun _ => Config S N) (fun _ => Config S N), (∀ n, (W n).ρ = gibbs (cutEnergy S N) β) ∧
      Tendsto (fun n => (W n).ℓ) atTop (𝓝 0) ∧ W.Area η G Λ ∧ W.Reads ħ T ∧ W.Balanced ∧ W.LinksHotter) ↔
    G + Λ • minkowskiMatrix d = α ħ η • T ∧ ∀ u, IsRestFrame u → 0 ≤ u ⬝ᵥ (T *ᵥ u) := by
  constructor
  · rintro ⟨W, -, -, area, reads, balanced, hot⟩
    exact ⟨(reads_iff hd hħ hη hG area (balanced.spent hd)).mp reads, fun u hu => hot.energy_nonneg hd hħ reads hu⟩
  rintro ⟨h, hpos⟩
  have hT : T.IsSymm := by
    rw [← inv_smul_smul₀ (α_pos hħ hη).ne' T, ← h]
    exact (hG.add ((minkowskiMatrix_isSymm d).smul _)).smul _
  -- the ratio of the temperatures at cut `n`, the heat of the full trade, and a ball of a small part of that weight
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1)
  have hr : ∀ n, r n < 1 := fun n => sub_lt_self _ (by positivity)
  let g : ℕ → ℝ := fun n => gap (cutEnergy S N) β (r n)
  have hg : ∀ n, 0 < g n := fun n => gap_pos _ _ _ (cutEnergy_nonconst hS hN) hβ (hr n)
  have hg0 : ∀ n : ℕ, 0 < g n / (n + 1) := fun n => div_pos (hg n) n.cast_add_one_pos
  obtain ⟨size, hs, hw⟩ := exists_weight (d := d) hd
  let W : Whole d (fun _ => Config S N) (fun _ => Config S N) := fun n =>
    twinBall (cutEnergy S N) β (r n) (hw _ (hg0 n)).1 fun u => Set.projIcc 0 1 zero_le_one
      (2 * Real.pi / ħ * (u ⬝ᵥ (T *ᵥ u)) / (n + 1))
  have hW : ∀ n, W.w n = g n / (n + 1) := fun n => (hw _ (hg0 n)).2
  have small : Tendsto (fun n => (W n).ℓ) atTop (𝓝 0) := by
    obtain ⟨K, hK⟩ := gap_bounded (cutEnergy S N) β
    refine hs.comp (squeeze_zero (fun n => (hg0 n).le) (fun n => ?_)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K))
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hK _) n.cast_add_one_pos.le
  have reads : W.Reads ħ T := ⟨hT, fun u hu => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * Real.pi / ħ * (u ⬝ᵥ (T *ᵥ u)))]
      with n hn
    have h0 : 0 ≤ 2 * Real.pi / ħ * (u ⬝ᵥ (T *ᵥ u)) := by have := hpos u hu; positivity
    have h1 : (W n).heat u = 2 * Real.pi / ħ * (u ⬝ᵥ (T *ᵥ u)) / (n + 1) * g n := by
      refine (twinBall_heat _ _ _ _ _ u).trans ?_
      rw [Set.projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩]
    rw [heatErr, h1, hW]
    have := (hg n).ne'; have := Real.pi_ne_zero
    field_simp
    ring⟩
  have own : ∀ n, (W n).Conserves (r n) := fun n => twinBall_conserves _ _ _ _ _
  have balanced : W.Balanced := balanced_of_ratio hħ reads own (by
    simpa only [sub_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1)
  exact ⟨W, fun _ => rfl, small, ((third_iff hd hħ hη hG hT).1 reads (balanced.spent hd)).mpr h, reads, balanced,
    r, hr, fun n u => (own n u).le⟩

/-! ## A universe filled with dust -/

/-- Dust at rest. -/
def dust (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := diagonal fun i => if i.val = 0 then 1 else 0

/-- Dust is matter that no multiple of the metric can stand for. -/
theorem dust_not_smul {d : ℕ} (hd : 2 ≤ d) {ρ₀ : ℝ} (hρ : ρ₀ ≠ 0) : ¬ ∃ c : ℝ, ρ₀ • dust d = c • minkowskiMatrix d := by
  rintro ⟨c, hc⟩
  have h0 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨0, by omega⟩
  have h1 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨1, by omega⟩
  simp [dust, minkowskiMatrix] at h0 h1
  exact hρ (by linarith)

open Unification.Geometry Unification.Geometry.StaticConformal Unification.Geometry.StaticWitness LinkHamiltonian LinkCone
open AreaMetricLorentz LinkMetricField
open Unification.Geometry.ConformalFRW (δ ev_C)

/-- Components in the frame of a clock at rest. -/
theorem frame_eq {n : ℕ} (U V : Scalar (n + 1)) (p : Vec (n + 1)) (M : Fin (n + 1) → Fin (n + 1) → ℝ) :
    frame U V p M = (diagonal fun a => (scale U V p a)⁻¹)ᵀ * of M * diagonal fun a => (scale U V p a)⁻¹ := by
  ext a b
  rw [diagonal_transpose, mul_diagonal, diagonal_mul, frame, of_apply, div_eq_mul_inv, mul_inv]; ring

theorem frameEin_eq {n : ℕ} (U V : Scalar (n + 1)) (p : Vec (n + 1)) : frameEin U V p =
    (diagonal fun a => (scale U V p a)⁻¹)ᵀ * atPoint p (Curvature.einsteinTrace (confStatic U V)) *
      diagonal fun a => (scale U V p a)⁻¹ := by
  have : of (einC U V 0 p) = atPoint p (Curvature.einsteinTrace (confStatic U V)) := by
    ext b c
    rw [of_apply, einC, zero_mul, add_zero, Curvature.einsteinTrace_eq, atPoint, Unification.Geometry.einsteinTensor,
      map_sub, map_mul, map_mul, ev_C]
  rw [frameEin, frame_eq, this]

/-- **The assumptions of `field_equation_of_links` hold together for a universe filled with dust**, at every point of a chart:
Einstein's static universe of radius `a`, with `ħ = η = 1` and `Λ = 1/a²`. Links and matter are the oscillators of any finite
set of primes, the matter at any one coldness. The heat reads dust of density `ρ₀`. -/
theorem dust_universe {P : Finset Nat.Primes} (hP : P.Nonempty) {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) {a : ℝ}
    (ha : a ≠ 0) : ∃ (S : LinkField) (F : Vec 4 → Matrix (Fin 4) (Fin 4) ℝ)
      (W : Vec 4 → Whole 4 (fun _ => Config P N) (fun _ => Config P N)) (ρ₀ : ℝ), 0 < ρ₀ ∧ ∀ p, S.Frame 1 p (F p) ∧
        (W p).Links 1 ((F p)ᵀ * atPoint p (Curvature.einsteinTrace (S.metric one_pos)) * F p) (S.ruleAt p (F p)) (1 / a ^ 2) ∧
        (W p).Balanced ∧ (W p).LinksHotter ∧ (W p).Reads 1 (ρ₀ • dust 4) ∧ ∀ n, (W p n).ρ = gibbs (cutEnergy P N) β := by
  have hα := α_pos (ħ := 1) (η := 1) one_pos one_pos
  set ρ₀ := 2 / a ^ 2 / α 1 1
  have hρ : α 1 1 * ρ₀ = 2 / a ^ 2 := mul_div_cancel₀ _ hα.ne'
  have hρ0 : 0 < ρ₀ := div_pos (by positivity) hα
  set V : Scalar (3 + 1) := esuV (n := 3) a
  set F : Vec 4 → Matrix (Fin 4) (Fin 4) ℝ := fun p => diagonal fun b => (scale 0 V p b)⁻¹
  -- curvature and stress in the frame at rest
  have hT : ∀ p, frameT 0 V (esuT a ρ₀) p = ρ₀ • dust 4 := fun p => by
    ext b c
    rw [esuT, frameT_fluid]
    fin_cases b <;> fin_cases c <;> simp [dust, δ]
  have hG : ∀ p, frameEin 0 V p + (1 / a ^ 2) • minkowskiMatrix 4 = α 1 1 • (ρ₀ • dust 4) := fun p => by
    rw [← hT p, frameEin_of_einstein (esu_einstein_three ha hρ p), sub_add_cancel]
  have sG : ∀ p, (frameEin 0 V p).IsSymm := fun p => by
    rw [frameEin_eq]; exact frame_symm (einsteinTrace_symm _) p _
  -- the links of the metric, and the view of a clock at rest
  have hu : ∀ p, IsUnit (F p).det := fun p => (isUnit_iff_isUnit_det _).1 (by
    rw [isUnit_diagonal, Pi.isUnit_iff]; exact fun b => (inv_ne_zero (scale_pos 0 V p b).ne').isUnit)
  have hF : ∀ p, (F p)ᵀ * gAt (confStatic 0 V) p * F p = minkowskiMatrix 4 := fun p =>
    (frame_eq _ _ _ _).symm.trans (frame_metric p)
  have hm : ∀ p, IsLorentzian (gAt (confStatic 0 V) p) := fun p => ⟨(F p)⁻¹, isUnit_nonsing_inv_det _ (hu p), by
    rw [← hF p]
    calc _ = (F p * (F p)⁻¹)ᵀ * gAt (confStatic 0 V) p * (F p * (F p)⁻¹) := by
          rw [mul_nonsing_inv _ (hu p), transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [transpose_mul, Matrix.mul_assoc]⟩
  obtain ⟨S, hS⟩ := (LinkField.metric_iff one_pos _).1 hm
  have hFr : ∀ p, S.Frame 1 p (F p) := fun p => (S.frame_iff one_pos).2 ⟨hu p, by rw [hS]; exact hF p⟩
  -- a whole at each point
  choose W hρW small area reads balanced hot using fun p => (whole_iff (d := 4) (by norm_num) hP hN hβ (sG p) (T := ρ₀ • dust 4)
    one_pos one_pos).mpr ⟨hG p, fun u _ => by
      rw [smul_mulVec, dotProduct_smul]
      exact mul_nonneg hρ0.le (Finset.sum_nonneg fun i _ => by
        rw [dust, mulVec_diagonal]; split <;> nlinarith [mul_self_nonneg (u i)])⟩
  refine ⟨S, F, W, ρ₀, hρ0, fun p => ⟨hFr p, ?_, balanced p, hot p, reads p, hρW p⟩⟩
  rw [links_iff_area one_pos (LinkField.counts_area (hFr p)) (small p), hS, ← frameEin_eq]
  exact area p

/-- The example meets the assumptions of the theorem word for word, and the field equation it gives has dust as its source. -/
example {P : Finset Nat.Primes} (hP : P.Nonempty) {a : ℝ} (ha : a ≠ 0) :
    ∃ (S : LinkField) (T : Tensor 4) (F : Vec 4 → Matrix (Fin 4) (Fin 4) ℝ) (ρ₀ : ℝ), 0 < ρ₀ ∧
      (∀ p, (F p)ᵀ * atPoint p T * F p = ρ₀ • dust 4) ∧ ∀ p a' b, ev p (Curvature.einsteinTrace (S.metric one_pos) a' b) +
        1 / a ^ 2 * ev p ((S.metric one_pos).g a' b) = 8 * Real.pi * Unification.Jacobson.newtonG 1 1 * ev p (T a' b) := by
  obtain ⟨S, F, W, ρ₀, hρ, h⟩ := dust_universe hP le_rfl one_pos ha
  obtain ⟨T, -, -, reads, hE⟩ := field_equation_of_links (U := Set.univ) S one_pos one_pos W F (fun p _ => (h p).1)
    (fun p _ => (h p).2.1) fun p _ => ((h p).2.2.1).spent (by norm_num)
  exact ⟨S, T, F, ρ₀, hρ, fun p => ((reads p trivial _).mp (h p).2.2.2.2.1).symm, fun p => hE p trivial⟩

end

end Unification.RegistrationCore.Whole

#print axioms Unification.RegistrationCore.Whole.whole_iff
#print axioms Unification.RegistrationCore.Whole.dust_universe

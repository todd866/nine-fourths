import Unification.RegistrationHeat.Whole
import Unification.RegistrationHeat.FoldThermo

/-!
# What the assumptions say at one point, and a whole made of prime oscillators (a consistency check only)

**Given.** Links and matter are two copies of one finite system, the matter at coldness `β` and the links a little
hotter. In each frame the two copies trade places with some weight (`TwoCopies.part`). That conserves energy.

**Proved.** `Whole.whole_iff`: at a single point a whole with all three assumptions can be found exactly when Einstein's
equation holds and no rest frame sees negative energy. Its matter can be the oscillators of any finite set of primes, at
any coldness (premise 4). `Whole.prime_whole`: dust is one case, in every dimension from two up.

**Not shown.** The example is fitted. Its curvature is chosen to match its matter, the size of each ball is chosen to
match the heat of a full trade, and the exchange of each frame is chosen to move the heat that frame asks for. It shows
that the assumptions can hold together. It is no evidence that they do. That the links are a second copy of the matter
is a choice too.
-/

namespace Unification.RegistrationCore.Whole

open Matrix Filter Topology MeasurementAsErasure ModularFlow EntropyFirstLaw FoldThermo
open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix)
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

/-- A ball of any weight. -/
theorem exists_weight (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) : ∃ ℓ, 0 < ℓ ∧ areaDeficitCoefficient d ℓ = x := by
  have hc := areaDeficitCoefficient_pos hd one_pos
  refine ⟨(x / areaDeficitCoefficient d 1) ^ ((d : ℝ)⁻¹), by positivity, ?_⟩
  have e : ∀ ℓ, areaDeficitCoefficient d ℓ = areaDeficitCoefficient d 1 * ℓ ^ d := fun ℓ => by
    unfold areaDeficitCoefficient; ring
  rw [e, Real.rpow_inv_natCast_pow (by positivity) (by omega), mul_div_cancel₀ _ hc.ne']

end TwoCopies

open TwoCopies

/-- **What the assumptions say at one point.** A whole with all three can be found exactly when Einstein's equation
holds and no rest frame sees negative energy. Its matter can be the oscillators of any finite set of primes, at any
coldness. -/
theorem whole_iff {d : ℕ} (hd : 2 ≤ d) {S : Finset Nat.Primes} (hS : S.Nonempty) {N : ℕ} (hN : 1 ≤ N) {β : ℝ}
    (hβ : 0 < β) {G T : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsSymm) (hT : T.IsSymm) {ħ η : ℝ} (hħ : 0 < ħ)
    (hη : 0 < η) :
    (∃ W : Whole d (fun _ => Config S N) (fun _ => Config S N), (∀ n, (W.ball n).ρ = gibbs (cutEnergy S N) β) ∧
      (W.G = G ∧ W.T = T ∧ W.ħ = ħ ∧ W.η = η) ∧ W.Area ∧ W.Charge ∧ W.OneTemperature) ↔
    (∃ Λ : ℝ, G + Λ • minkowskiMatrix d = (8 * Real.pi * Unification.Jacobson.newtonG ħ η) • T) ∧
      ∀ u, IsRestFrame u → 0 ≤ u ⬝ᵥ (T *ᵥ u) := by
  constructor
  · rintro ⟨W, -, ⟨rfl, rfl, rfl, rfl⟩, a, c, o⟩
    obtain ⟨Λ, -, h⟩ := W.einstein hd a c (W.spent_of_oneTemperature hd c o)
    exact ⟨⟨Λ, h⟩, fun u hu => W.energy_nonneg hd c o hu⟩
  rintro ⟨⟨Λ, h⟩, hpos⟩
  -- the ratio of the temperatures at cut `n`, the heat of the full trade, and a ball of a small part of that weight
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1)
  have hr : ∀ n, r n < 1 := fun n => sub_lt_self _ (by positivity)
  let g : ℕ → ℝ := fun n => gap (cutEnergy S N) β (r n)
  have hg : ∀ n, 0 < g n := fun n => gap_pos _ _ _ (cutEnergy_nonconst hS hN) hβ (hr n)
  choose ℓ hℓ hw using fun n : ℕ => exists_weight hd (div_pos (hg n) n.cast_add_one_pos)
  let W : Whole d (fun _ => Config S N) (fun _ => Config S N) :=
    ⟨fun n => twinBall (cutEnergy S N) β (r n) (hℓ n) fun u => Set.projIcc 0 1 zero_le_one
      (2 * Real.pi / ħ * (u ⬝ᵥ (T *ᵥ u)) / (n + 1)), fun _ => Λ, G, T, hG, hT, ħ, hħ, η, hη⟩
  have charge : W.Charge := fun u hu => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * Real.pi / ħ * (u ⬝ᵥ (T *ᵥ u)))]
      with n hn
    have h0 : 0 ≤ 2 * Real.pi / ħ * (u ⬝ᵥ (T *ᵥ u)) := by have := hpos u hu; positivity
    have h1 : (W.ball n).heat u = 2 * Real.pi / ħ * (u ⬝ᵥ (T *ᵥ u)) / (n + 1) * g n := by
      refine (twinBall_heat _ _ _ _ _ u).trans ?_
      rw [Set.projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩]
    show 0 = ħ / (2 * Real.pi) * (W.ball n).heat u / W.w n - u ⬝ᵥ (T *ᵥ u)
    rw [h1, show W.w n = g n / (n + 1) from hw n]
    have := (hg n).ne'; have := Real.pi_ne_zero
    field_simp
    ring
  have one : W.OneTemperature := ⟨r, fun n => twinBall_conserves _ _ _ _ _, hr, by
    simpa only [sub_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1⟩
  exact ⟨W, fun _ => rfl, ⟨rfl, rfl, rfl, rfl⟩, ((W.third_iff hd).1 charge
    (W.spent_of_oneTemperature hd charge one)).mpr ⟨Λ, tendsto_const_nhds, h⟩, charge, one⟩

/-- Dust at rest. -/
def dust (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := diagonal fun i => if i.val = 0 then 1 else 0

/-- **Dust carried by prime oscillators**, in every dimension from two up: matter that is not a multiple of the
metric. -/
theorem prime_whole {d : ℕ} (hd : 2 ≤ d) {S : Finset Nat.Primes} (hS : S.Nonempty) {N : ℕ} (hN : 1 ≤ N) {β : ℝ}
    (hβ : 0 < β) : ∃ W : Whole d (fun _ => Config S N) (fun _ => Config S N),
      (∀ n, (W.ball n).ρ = gibbs (cutEnergy S N) β) ∧ W.T = dust d ∧ (¬ ∃ c : ℝ, W.T = c • minkowskiMatrix d) ∧
        W.Area ∧ W.Charge ∧ W.OneTemperature := by
  have hs : (dust d).IsSymm := isSymm_diagonal _
  obtain ⟨W, hρ, ⟨-, hT, -⟩, h⟩ := (whole_iff hd hS hN hβ (hs.smul (8 * Real.pi * Unification.Jacobson.newtonG 1 1)) hs
    one_pos one_pos).mpr ⟨⟨0, by rw [zero_smul, add_zero]⟩, fun u _ => Finset.sum_nonneg fun i _ => by
      rw [dust, mulVec_diagonal]; split <;> nlinarith [mul_self_nonneg (u i)]⟩
  refine ⟨W, hρ, hT, ?_, h⟩
  rintro ⟨c, hc⟩
  rw [hT] at hc
  have h0 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨0, by omega⟩
  have h1 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨1, by omega⟩
  simp [dust, minkowskiMatrix] at h0 h1
  linarith

end

end Unification.RegistrationCore.Whole

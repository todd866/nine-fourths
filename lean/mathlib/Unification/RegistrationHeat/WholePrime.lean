import Unification.RegistrationHeat.Whole
import Unification.RegistrationHeat.RindlerModes

/-!
# An example: a whole whose matter is prime oscillators

This is a check that `area`, `charge` and `spent` can all hold with matter present. It is not
evidence that they do.

**Given.** The stress of dust at rest. Cut `n` is a ball of radius `1/(n + 1)` whose link is one
maximally mixed qubit and whose matter is a finite set of prime oscillators, two levels each,
thermal for the ball's own flow (`PrimeMatter`).

**Chosen to fit.** `G` is set to `2π T`, which is `8πG_N T` for `ħ = η = 1`. The oscillators'
temperature and the number of primes are chosen cut by cut. In each frame the exchange stops at the
prime where the link has lost what `T(u,u)` asks for (`stop`).

**Proved.** `push`: the link can be swapped with the oscillators 2, 3, 5, … in turn by one
reversible step. `Chain.waste` and `Chain.hit`: the waste is small, and any loss up to `½` is met
closely. `errors`: from some cut on the three errors are at most `3/(n + 1)`. `prime_whole`: so
there is such a whole, carrying dust, for every `d ≥ 2`.

**NOT SHOWN.** That anything picks this `G`, these oscillators or this stopping rule.
-/

namespace Unification.RegistrationCore.Whole.Chain
open Filter Topology
noncomputable section
/-- The chance that a two-level oscillator with gap `y` is up, `1/(1 + e^y)`. -/
def f (y : ℝ) : ℝ := (1 + Real.exp y)⁻¹
/-- The chance is positive. -/
theorem f_pos (y : ℝ) : 0 < f y := by unfold f; positivity
/-- The chance is less than one. -/
theorem f_lt (y : ℝ) : f y < 1 := by
  unfold f; exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos y])
/-- At gap zero the chance is one half. -/
theorem f_zero : f 0 = 2⁻¹ := by norm_num [f]
/-- The chance falls as the gap grows. -/
theorem f_anti {a b : ℝ} (h : a ≤ b) : f b ≤ f a := by
  unfold f; have := Real.exp_le_exp.mpr h; gcongr
/-- How fast the chance falls: by at most `(b − a) e^{−a}` from `a` to `b`. -/
theorem f_step {a b : ℝ} (h : a ≤ b) : f a - f b ≤ (b - a) * Real.exp (-a) := by
  have hA := Real.exp_pos a
  have hB := Real.exp_pos b
  have h1 : Real.exp (-(b - a)) ≥ 1 - (b - a) := by linarith [Real.add_one_le_exp (-(b-a))]
  have e1 : Real.exp a = Real.exp b * Real.exp (-(b - a)) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp b - Real.exp a ≤ (b - a) * Real.exp b := by rw [e1]; nlinarith
  have h0 : 0 ≤ Real.exp b - Real.exp a := sub_nonneg.mpr (Real.exp_le_exp.mpr h)
  have e : f a - f b = (Real.exp b - Real.exp a) / ((1 + Real.exp a) * (1 + Real.exp b)) := by
    unfold f; field_simp; ring
  rw [e, div_le_iff₀ (by positivity), Real.exp_neg]
  calc _ ≤ (b - a) * Real.exp b := h2
    _ = (b - a) * (Real.exp a)⁻¹ * (Real.exp a * Real.exp b) := by field_simp
    _ ≤ _ := by
      have : 0 ≤ b - a := by linarith
      gcongr <;> linarith

/-- The entropy of a bit lies below its tangent at gap `y`. -/
theorem tangent {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (y : ℝ) :
    Real.binEntropy a ≤ Real.binEntropy (f y) + (a - f y) * y := by
  have hf := f_pos y
  have hf1 := f_lt y
  have hg : 0 < 1 - f y := by linarith
  have ha : 0 < 1 - a := by linarith
  have hr : Real.log (1 - f y) = Real.log (f y) + y := by
    have : 1 - f y = f y * Real.exp y := by unfold f; field_simp; ring
    rw [this, Real.log_mul hf.ne' (Real.exp_pos y).ne', Real.log_exp]
  have l1 : Real.log (f y) - Real.log a ≤ f y / a - 1 := by
    rw [← Real.log_div hf.ne' h0.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
  have l2 : Real.log (1 - f y) - Real.log (1 - a) ≤ (1 - f y) / (1 - a) - 1 := by
    rw [← Real.log_div hg.ne' ha.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
  have k1 := mul_le_mul_of_nonneg_left l1 h0.le
  have k2 := mul_le_mul_of_nonneg_left l2 ha.le
  have e1 : a * (f y / a - 1) = f y - a := by field_simp
  have e2 : (1 - a) * ((1 - f y) / (1 - a) - 1) = a - f y := by field_simp; ring
  rw [e1] at k1; rw [e2] at k2
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  rw [hr] at k2 ⊢
  nlinarith

/-- The prime with index `j`, counting from 2 at `j = 0`. -/
abbrev pr (j : ℕ) : ℕ := Nat.nth Nat.Prime j
/-- `pr j` is prime. -/
theorem pr_prime (j : ℕ) : (pr j).Prime := Nat.prime_nth_prime j

/-- The gap of the link after `j` swaps: 0 at the start, `β log p` after the oscillator of the prime
`p`. -/
def y (β : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => β * Real.log (pr j)

variable {β : ℝ}

/-- The gap is never negative. -/
theorem y_nonneg (hβ : 0 < β) (j : ℕ) : 0 ≤ y β j := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact mul_nonneg hβ.le (Real.log_nonneg (by exact_mod_cast (pr_prime j).one_lt.le))

/-- The gap grows at each swap, by at most `β log 2`: the next prime is at most twice the last
(Bertrand). -/
theorem y_step (hβ : 0 < β) (j : ℕ) : y β j ≤ y β (j+1) ∧ y β (j+1) - y β j ≤ β * Real.log 2 := by
  cases j with
  | zero =>
    have : pr 0 = 2 := Nat.nth_prime_zero_eq_two
    refine ⟨y_nonneg hβ 1, ?_⟩
    show β * Real.log (pr 0) - 0 ≤ _
    rw [this]; simp
  | succ j =>
    have hp := pr_prime j
    have hq := pr_prime (j+1)
    have hlt : pr j < pr (j+1) := Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self j)
    have hle : pr (j+1) ≤ 2 * pr j := by
      obtain ⟨r, hr, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (pr j) hp.ne_zero
      by_contra hc
      push Not at hc
      have h3 : r < pr (j+1) := by omega
      have h4 : r ≤ pr j := Nat.le_nth_of_lt_nth_succ h3 hr
      exact absurd h1 (not_lt.mpr h4)
    have p0 : (0:ℝ) < pr j := by exact_mod_cast hp.pos
    have q0 : (0:ℝ) < pr (j+1) := by exact_mod_cast hq.pos
    have a1 : Real.log (pr j) ≤ Real.log (pr (j+1)) := Real.log_le_log p0 (by exact_mod_cast hlt.le)
    have a2 : Real.log (pr (j+1)) ≤ Real.log 2 + Real.log (pr j) := by
      rw [← Real.log_mul (by norm_num) p0.ne']
      exact Real.log_le_log q0 (by exact_mod_cast hle)
    refine ⟨mul_le_mul_of_nonneg_left a1 hβ.le, ?_⟩
    show β * _ - β * _ ≤ _
    nlinarith

/-- The entropy the link has lost after `j` swaps. -/
def drop (β : ℝ) (j : ℕ) : ℝ := Real.log 2 - Real.binEntropy (f (y β j))
/-- The modular energy the oscillators have taken in after `j` swaps. -/
def Q (β : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => Q β j + (f (y β j) - f (y β (j+1))) * y β (j+1)

/-- Before the first swap nothing is lost. -/
theorem drop_zero : drop β 0 = 0 := by
  show Real.log 2 - Real.binEntropy (f 0) = 0
  rw [f_zero, Real.binEntropy_two_inv, sub_self]

/-- What the oscillators take in exceeds what the link loses, by at most `β log 2` times `½ − f`. -/
theorem waste (hβ : 0 < β) (j : ℕ) :
    Q β j - drop β j ≤ β * Real.log 2 * (2⁻¹ - f (y β j)) ∧ 0 ≤ Q β j - drop β j := by
  induction j with
  | zero => rw [drop_zero]; simp [Q, y, f_zero]
  | succ j ih =>
    obtain ⟨s1, s2⟩ := y_step hβ j
    have d := f_anti s1
    have t1 := tangent (f_pos (y β (j+1))) (f_lt _) (y β j)
    have t2 := tangent (f_pos (y β j)) (f_lt _) (y β (j+1))
    simp only [Q, drop] at ih ⊢
    constructor
    · nlinarith [ih.1, mul_le_mul_of_nonneg_left s2 (sub_nonneg.mpr d)]
    · nlinarith [ih.2]

/-- Each swap raises the loss, by at most `β log 2 (1 + β log 2)`. -/
theorem drop_step (hβ : 0 < β) (j : ℕ) :
    drop β j ≤ drop β (j+1) ∧ drop β (j+1) - drop β j ≤ β * Real.log 2 * (1 + β * Real.log 2) := by
  obtain ⟨s1, s2⟩ := y_step hβ j
  have d := f_anti s1
  have y0 := y_nonneg hβ j
  have t1 := tangent (f_pos (y β (j+1))) (f_lt _) (y β j)
  have t2 := tangent (f_pos (y β j)) (f_lt _) (y β (j+1))
  set L := β * Real.log 2
  have hL : 0 ≤ L := mul_nonneg hβ.le (Real.log_nonneg (by norm_num))
  simp only [drop]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr d) y0]
  · have hs := f_step s1
    have hx := Real.exp_pos (-(y β j))
    have hx1 : Real.exp (-(y β j)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hx2 : y β j * Real.exp (-(y β j)) ≤ 1 := by
      have h := Real.add_one_le_exp (y β j)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
    have a1 : f (y β j) - f (y β (j+1)) ≤ L * Real.exp (-(y β j)) :=
      hs.trans (mul_le_mul_of_nonneg_right s2 hx.le)
    have a2 : (f (y β j) - f (y β (j+1))) * y β (j+1) ≤ L * Real.exp (-(y β j)) * (y β j + L) :=
      mul_le_mul a1 (by linarith) (y_nonneg hβ _) (by positivity)
    have a3 : L * Real.exp (-(y β j)) * (y β j + L) ≤ L * (1 + L) := by
      have : Real.exp (-(y β j)) * (y β j + L) ≤ 1 + L := by nlinarith
      calc _ = L * (Real.exp (-(y β j)) * (y β j + L)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hL
    nlinarith

/-- The gap goes to infinity. -/
theorem y_tendsto (hβ : 0 < β) : Tendsto (y β) atTop atTop := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine Tendsto.const_mul_atTop hβ (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ?_))
  exact (Nat.nth_strictMono Nat.infinite_setOf_prime).tendsto_atTop

/-- The loss tends to `log 2`, all of the link's entropy. -/
theorem drop_tendsto (hβ : 0 < β) : Tendsto (drop β) atTop (𝓝 (Real.log 2)) := by
  have h1 : Tendsto (fun x => f x) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 Real.tendsto_exp_atTop)
  have h2 := (Real.binEntropy_continuous.tendsto 0).comp (h1.comp (y_tendsto hβ))
  rw [Real.binEntropy_zero] at h2
  have h3 := h2.const_sub (Real.log 2)
  rw [sub_zero] at h3
  exact h3

/-- If `β log 2 ≤ 1`, one number of primes serves every target: any loss `0 < τ ≤ ½` is met to
within `2 β log 2` by stopping at the right prime. -/
theorem hit (hβ : 0 < β) (hL : β * Real.log 2 ≤ 1) : ∃ m : ℕ, ∀ τ, 0 < τ → τ ≤ 1 / 2 → ∃ j ≤ m,
    |drop β j - τ| ≤ 2 * (β * Real.log 2) := by
  have h2 := Real.log_two_gt_d9
  obtain ⟨m, hm⟩ := ((drop_tendsto hβ).eventually (lt_mem_nhds (show (1/2 : ℝ) < Real.log 2 by linarith))).exists
  refine ⟨m, fun τ h0 h1 => ?_⟩
  classical
  have hex : ∃ j, τ ≤ drop β j := ⟨m, by linarith⟩
  have hs := Nat.find_spec hex
  have hle : Nat.find hex ≤ m := Nat.find_min' hex (by linarith)
  refine ⟨Nat.find hex, hle, ?_⟩
  rcases hj : Nat.find hex with _ | j
  · rw [hj, drop_zero] at hs; linarith
  · have hn := Nat.find_min hex (m := j) (by omega)
    push Not at hn
    rw [hj] at hs
    have hst := (drop_step hβ j).2
    have hL0 : 0 ≤ β * Real.log 2 := by positivity
    rw [abs_of_nonneg (by linarith)]
    nlinarith
end
end Unification.RegistrationCore.Whole.Chain

namespace Unification.RegistrationCore.Whole
open Matrix Filter Topology MeasurementAsErasure
open scoped Kronecker
open Unification.Jacobson (minkowskiMatrix)
open Unification.EntanglementEquilibrium
open Unification.RegistrationCore.SectorArea (SectorBall maxMixed)
open Unification.RegistrationCore.ModularFlow Unification.RegistrationCore.EntropyFirstLaw
open Unification.RegistrationCore.CutStationarity (margL margM)
open Unification.RegistrationCore.FoldThermo Unification.RegistrationCore.RindlerModes
open Chain
noncomputable section
/-- The ball's matter is a finite set of prime oscillators (premise 4), in the thermal state of the
ball's own flow at surface gravity `κ`, and its charge is their boost charge. -/
structure PrimeMatter {d : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {S : Finset Nat.Primes} {N : ℕ} (B : SectorBall d A (Config S N)) where
  κ : ℝ
  κ_pos : 0 < κ
  state : B.ρ = (primeModes S B.ħ κ B.ħ_pos κ_pos).cutState N
  boost : B.modular.boost = ham (primeModes S B.ħ κ B.ħ_pos κ_pos).boostEig

section
variable {d : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {S : Finset Nat.Primes} {N : ℕ} (B : SectorBall d A (Config S N)) (P : PrimeMatter B)

/-- The charge a ball of prime oscillators takes is `ħ/κ` times the change of the mean logarithm of
the number their levels spell. -/
theorem prime_charge (u : Fin d → ℝ) : B.deltaK u = B.ħ / P.κ *
    ∑ c, (((margM (B.σJ u)).mat c c).re - (B.ρ.mat c c).re) * Real.log (level S N c) := by
  have key : ∀ σ : DensityMatrix (Config S N), boostCharge B.modular σ =
      B.ħ / P.κ * ∑ c, (σ.mat c c).re * Real.log (level S N c) := by
    intro σ
    rw [boostCharge, P.boost, Matrix.trace]
    simp only [Matrix.diag, ham, mul_diagonal, Complex.re_sum, Complex.re_mul_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [WedgeModes.boostEig_eq, ← cutEnergy_eq_log_level]
    have : (primeModes S B.ħ P.κ B.ħ_pos P.κ_pos).freqEnergy c = cutEnergy S N c :=
      Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [this]
    show _ * (B.ħ / P.κ * _) = _
    ring
  rw [SectorBall.deltaK, key, key, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by ring

/-- Any reversible change of a maximally mixed link sector and a set of prime oscillators makes a
`SectorBall`, whatever symmetric `G` and `T` are. -/
def primeBall {d : ℕ} (G T : Matrix (Fin d) (Fin d) ℝ) (hG : G.IsSymm) (hT : T.IsSymm)
    (S : Finset Nat.Primes) (N : ℕ) {ħ κ ℓ E a : ℝ} (hħ : 0 < ħ) (hκ : 0 < κ) (hℓ : 0 < ℓ) (hE : 0 < E)
    (ha : 0 < a) (U : (Fin d → ℝ) → Matrix (A × Config S N) (A × Config S N) ℂ)
    (hU : ∀ u, (U u)ᴴ * U u = 1) : SectorBall d A (Config S N) where
  einstein := G
  stress := T
  einstein_symm := hG
  stress_symm := hT
  ħ := ħ
  ħ_pos := hħ
  ℓ := ℓ
  ℓ_pos := hℓ
  referenceCurvature := 0
  X := 0
  E := E
  E_pos := hE
  a := a
  a_pos := ha
  ρL := SectorArea.maxMixed A
  cL := (Fintype.card A : ℝ)⁻¹
  ρL_scalar := rfl
  ρ := (primeModes S ħ κ hħ hκ).cutState N
  faithful := WedgeModes.cut_faithful _ N
  modular := WedgeModes.modular _ N
  modular_ħ := rfl
  σJ u := unitaryConjDensity (hU u) (CutStationarity.kronDensity (SectorArea.maxMixed A) _)
  U := U
  U_unitary := hU
  joint _ := rfl
end

section Shift
variable {S : Finset Nat.Primes}

/-- One qubit link, and a two-level oscillator for each prime of `S`. -/
abbrev Cell (S : Finset Nat.Primes) := Fin 2 × Config S 1

/-- The weights of a bit that is up with chance `x`. -/
def wt (x : ℝ) (b : Fin 2) : ℝ := if b = 0 then 1 - x else x
/-- The two weights add to one. -/
theorem wt_sum (x : ℝ) : ∑ b, wt x b = 1 := by simp [wt, Fin.sum_univ_two]

/-- Independent bits: the link up with chance `r`, the oscillator of `p` up with chance `q p`. -/
def ps (r : ℝ) (q : S → ℝ) (x : Cell S) : ℝ := wt r x.1 * ∏ p, wt (q p) (x.2 p)

/-- The link changes places with the oscillator `s`. -/
def swapE (s : S) : Equiv.Perm (Cell S) where
  toFun x := (x.2 s, Function.update x.2 s x.1)
  invFun x := (x.2 s, Function.update x.2 s x.1)
  left_inv x := by simp
  right_inv x := by simp

/-- Changing places exchanges the link's chance and the oscillator's. -/
theorem ps_swap (r : ℝ) (q : S → ℝ) (s : S) (x : Cell S) :
    ps r q (swapE s x) = ps (q s) (Function.update q s r) x := by
  simp only [ps, swapE, Equiv.coe_fn_mk]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), ← Finset.mul_prod_erase _ (fun p => wt (Function.update q s r p) (x.2 p)) (Finset.mem_univ s)]
  simp only [Function.update_self]
  have : ∏ p ∈ Finset.univ.erase s, wt (q p) (Function.update x.2 s x.1 p) =
      ∏ p ∈ Finset.univ.erase s, wt (Function.update q s r p) (x.2 p) :=
    Finset.prod_congr rfl fun p hp => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hp), Function.update_of_ne (Finset.ne_of_mem_erase hp)]
  rw [this]; ring

/-- The weights of the link by itself. -/
theorem ps_link (r : ℝ) (q : S → ℝ) (b : Fin 2) : ∑ c, ps r q (b, c) = wt r b := by
  simp only [ps, ← Finset.mul_sum]
  have h := Fintype.prod_sum (fun (p : S) (b : Fin 2) => wt (q p) b)
  simp only [wt_sum, Finset.prod_const_one] at h
  have h' : (∑ c : Config S 1, ∏ p, wt (q p) (c p)) = 1 := h.symm
  rw [h', mul_one]

/-- The mean level of the oscillator `s` is its chance `q s`. -/
theorem ps_clock (r : ℝ) (q : S → ℝ) (s : S) :
    ∑ x : Cell S, ps r q x * ((x.2 s : ℕ) : ℝ) = q s := by
  rw [Fintype.sum_prod_type]
  have h0 : ∀ b : Fin 2, ∑ c : Config S 1, ps r q (b, c) * ((c s : ℕ) : ℝ) = wt r b * q s := by
    intro b
    have h := Fintype.prod_sum (fun (p : S) (b : Fin 2) => wt (q p) b * if p = s then ((b : ℕ) : ℝ) else 1)
    have e1 : ∀ p : S, (∑ b : Fin 2, wt (q p) b * if p = s then ((b : ℕ) : ℝ) else 1) =
        if p = s then q s else 1 := by
      intro p
      by_cases hp : p = s
      · subst hp; simp [wt, Fin.sum_univ_two]
      · simpa [hp] using wt_sum (q p)
    simp only [e1, Finset.prod_ite_eq', Finset.mem_univ, ite_true, Finset.prod_mul_distrib] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ps]; ring
  simp_rw [h0]
  rw [← Finset.sum_mul, wt_sum, one_mul]

/-- The mean of `log n`, `n` the number the oscillators' levels spell, is `Σ_p q_p log p`. -/
theorem ps_energy (r : ℝ) (q : S → ℝ) :
    ∑ x : Cell S, ps r q x * cutEnergy S 1 x.2 = ∑ p : S, q p * Real.log (p.1 : ℕ) := by
  simp only [cutEnergy, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← ps_clock r q p, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [Unification.Primes.modeEnergy]; ring

/-- **The link swapped with the oscillators 2, 3, 5, … in turn.** After `j` swaps, made as one
reversible rearrangement, the link holds the last oscillator's chance and the oscillators have taken
in `Q`. -/
theorem push (β : ℝ) (m : ℕ) (hS : ∀ j < m, (⟨pr j, pr_prime j⟩ : Nat.Primes) ∈ S) (j : ℕ) (hj : j ≤ m) :
    ∃ (π : Equiv.Perm (Cell S)) (q : S → ℝ),
      (∀ x, ps (f 0) (fun p => f (β * Real.log (p.1 : ℕ))) (π x) = ps (f (y β j)) q x) ∧
      (∀ i, j ≤ i → ∀ h : i < m, q ⟨_, hS i h⟩ = f (y β (i+1))) ∧
      β * ∑ p : S, (q p - f (β * Real.log (p.1 : ℕ))) * Real.log (p.1 : ℕ) = Q β j := by
  induction j with
  | zero => exact ⟨1, _, fun _ => rfl, fun _ _ _ => rfl, by simp [Q]⟩
  | succ j ih =>
    obtain ⟨π, q, h1, h2, h3⟩ := ih (by omega)
    set s : S := ⟨_, hS j (by omega)⟩ with hs
    have hqs : q s = f (y β (j+1)) := h2 j le_rfl (by omega)
    refine ⟨(swapE s).trans π, Function.update q s (f (y β j)), fun x => ?_, fun i hi h => ?_, ?_⟩
    · rw [Equiv.trans_apply, h1, ps_swap, hqs]
    · rw [Function.update_of_ne, h2 i (by omega) h]
      intro e
      have e1 : pr i = pr j := congrArg (fun p : S => ((p.1 : Nat.Primes) : ℕ)) e
      have := Nat.nth_injective Nat.infinite_setOf_prime e1
      omega
    · have key : ∑ p : S, (Function.update q s (f (y β j)) p - f (β * Real.log (p.1 : ℕ))) * Real.log (p.1 : ℕ)
          = ∑ p : S, (q p - f (β * Real.log (p.1 : ℕ))) * Real.log (p.1 : ℕ) +
            (f (y β j) - f (y β (j+1))) * Real.log (pr j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
          ← Finset.add_sum_erase _ (fun p : S => (q p - f (β * Real.log (p.1 : ℕ))) * Real.log (p.1 : ℕ)) (Finset.mem_univ s)]
        rw [Finset.sum_congr rfl fun p hp => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]]
        simp only [Function.update_self, hqs]
        ring
      rw [key, mul_add, h3, Q, y]; ring

/-- A rearrangement of the states, as a matrix. -/
def permM (π : Equiv.Perm (Cell S)) : Matrix (Cell S) (Cell S) ℂ := (1 : Matrix _ _ ℂ).submatrix π id

/-- A rearrangement is unitary. -/
theorem permM_unitary (π : Equiv.Perm (Cell S)) : (permM π)ᴴ * permM π = 1 := by
  ext i j
  simp only [permM, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply,
    Matrix.conjTranspose_apply, id]
  rw [Equiv.sum_comp π (fun k => star (if k = i then (1:ℂ) else 0) * if k = j then 1 else 0)]
  simp [Finset.sum_ite_eq, eq_comm, apply_ite]

/-- On a diagonal state it rearranges the weights. -/
theorem permM_conj (π : Equiv.Perm (Cell S)) (g : Cell S → ℂ) :
    permM π * diagonal g * (permM π)ᴴ = diagonal fun x => g (π x) := by
  ext i j
  simp only [permM, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply, diagonal_apply,
    Matrix.conjTranspose_apply, id]
  by_cases h : i = j
  · subst h; simp
  · have : π j ≠ π i := fun e => h (π.injective e).symm
    simp [h, this]

/-- The starting state, a maximally mixed link and thermal oscillators, is diagonal with independent
weights. -/
theorem start (β : ℝ) : (maxMixed (Fin 2)).mat ⊗ₖ (gibbs (cutEnergy S 1) β).mat =
    diagonal fun x : Cell S => ((ps (f 0) (fun p => f (β * Real.log (p.1 : ℕ))) x : ℝ) : ℂ) := by
  have h1 : (maxMixed (Fin 2)).mat = diagonal fun _ => (((2:ℝ)⁻¹ : ℝ) : ℂ) := by
    show ((((Fintype.card (Fin 2) : ℝ))⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [Fintype.card_fin, Matrix.smul_one_eq_diagonal]; norm_num
  rw [h1, gibbs, diagonal_kronecker_diagonal]
  congr 1; funext x
  rw [← Complex.ofReal_mul]; congr 1
  rw [prob_cut, ps, f_zero]
  congr 1
  · unfold wt; split <;> norm_num
  · refine Finset.prod_congr rfl fun p _ => ?_
    have e : truncMode 1 β p.1 = 1 + Real.exp (-(β * Real.log (p.1 : ℕ))) := by
      simp [truncMode, Finset.sum_range_succ, CondensationAxis.occupation, Unification.Primes.modeEnergy]
    have hx := Real.exp_pos (β * Real.log (p.1 : ℕ))
    rw [e]
    rcases Fin.exists_fin_two.mp ⟨x.2 p, rfl⟩ with h | h <;> rw [h] <;>
      simp [wt, f, CondensationAxis.occupation, Unification.Primes.modeEnergy, Real.exp_neg] <;> field_simp <;> ring
end Shift

section Whole
variable {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) (hT : T.IsSymm)

/-- The weight of the ball at cut `n`, whose radius is `1/(n + 1)`. -/
def cN (d n : ℕ) : ℝ := areaDeficitCoefficient d (1 / ((n : ℝ) + 1))
/-- The weight is positive. -/
theorem cN_pos (hd : 2 ≤ d) (n : ℕ) : 0 < cN d n := areaDeficitCoefficient_pos hd (by positivity)
/-- The weight goes to zero. -/
theorem cN_tendsto (hd : 2 ≤ d) : Tendsto (cN d) atTop (𝓝 0) := by
  have hc : Continuous fun ℓ : ℝ => areaDeficitCoefficient d ℓ := by
    unfold areaDeficitCoefficient; fun_prop
  have := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h0 : areaDeficitCoefficient d 0 = 0 := by
    simp [areaDeficitCoefficient, zero_pow (show d ≠ 0 by omega)]
  rw [h0] at this; exact this

/-- The oscillators' inverse temperature at cut `n`. It goes to zero. -/
def bN (d n : ℕ) : ℝ := min (cN d n) 1 / ((n : ℝ) + 1) / Real.log 2
/-- The inverse temperature is positive. -/
theorem bN_pos (hd : 2 ≤ d) (n : ℕ) : 0 < bN d n := by
  have := cN_pos hd n; have := Real.log_pos (show (1:ℝ) < 2 by norm_num); unfold bN; positivity
/-- `β log 2` at cut `n`, written out. -/
theorem bN_L (n : ℕ) : bN d n * Real.log 2 = min (cN d n) 1 / ((n : ℝ) + 1) := by
  have := Real.log_pos (show (1:ℝ) < 2 by norm_num); unfold bN; field_simp
/-- `β log 2` is at most one. -/
theorem bN_le_one (n : ℕ) : bN d n * Real.log 2 ≤ 1 := by
  rw [bN_L, div_le_one (by positivity)]
  have : (0:ℝ) ≤ n := by positivity
  linarith [min_le_right (cN d n) 1]
/-- `β log 2` is at most the ball's weight divided by `n + 1`. -/
theorem bN_le (hd : 2 ≤ d) (n : ℕ) : bN d n * Real.log 2 ≤ cN d n / ((n : ℝ) + 1) := by
  rw [bN_L]; gcongr; exact min_le_left _ _

/-- The number of primes at cut `n`. -/
def mN (hd : 2 ≤ d) (n : ℕ) : ℕ := (hit (bN_pos hd n) (bN_le_one n)).choose
/-- The primes of cut `n`: the first `mN`. -/
def SN (hd : 2 ≤ d) (n : ℕ) : Finset Nat.Primes :=
  (Finset.range (mN hd n)).map ⟨fun j => ⟨pr j, pr_prime j⟩, fun i j h =>
    Nat.nth_injective Nat.infinite_setOf_prime (congrArg Subtype.val h)⟩
/-- The first `mN` primes are among them. -/
theorem SN_mem (hd : 2 ≤ d) (n j : ℕ) (h : j < mN hd n) : (⟨pr j, pr_prime j⟩ : Nat.Primes) ∈ SN hd n :=
  Finset.mem_map.mpr ⟨j, Finset.mem_range.mpr h, rfl⟩

/-- The entropy the link has to lose in frame `u`: `2π` times the ball's weight times `T(u,u)`. -/
def ask (n : ℕ) (u : Fin d → ℝ) : ℝ := 2 * Real.pi * (cN d n * (u ⬝ᵥ (T *ᵥ u)))

open Classical in
/-- The swap at which the exchange stops in frame `u`. -/
def stop (hd : 2 ≤ d) (n : ℕ) (u : Fin d → ℝ) : ℕ :=
  if h : 0 < ask T n u ∧ ask T n u ≤ 1/2 then
    ((hit (bN_pos hd n) (bN_le_one n)).choose_spec _ h.1 h.2).choose else 0
/-- The exchange stops within the primes of the cut. -/
theorem stop_le (hd : 2 ≤ d) (n : ℕ) (u : Fin d → ℝ) : stop T hd n u ≤ mN hd n := by
  unfold stop; split
  · next h => exact ((hit (bN_pos hd n) (bN_le_one n)).choose_spec _ h.1 h.2).choose_spec.1
  · omega
/-- If the loss asked for is above 0 and at most `½`, stopping there meets it to within `2 β log 2`.
-/
theorem stop_near (hd : 2 ≤ d) (n : ℕ) (u : Fin d → ℝ) (h : 0 < ask T n u ∧ ask T n u ≤ 1/2) :
    |drop (bN d n) (stop T hd n u) - ask T n u| ≤ 2 * (bN d n * Real.log 2) := by
  unfold stop; rw [dif_pos h]
  exact ((hit (bN_pos hd n) (bN_le_one n)).choose_spec _ h.1 h.2).choose_spec.2

/-- The rearrangement in frame `u`: the link swapped with the oscillators up to `stop`. -/
def permN (hd : 2 ≤ d) (n : ℕ) (u : Fin d → ℝ) : Equiv.Perm (Cell (SN hd n)) :=
  (push (bN d n) (mN hd n) (SN_mem hd n) _ (stop_le T hd n u)).choose

/-- The ball of cut `n`. Its `G` is set to `2π T`. -/
def primeBallN (hd : 2 ≤ d) (n : ℕ) : SectorBall d (Fin 2) (Config (SN hd n) 1) :=
  primeBall ((2 * Real.pi) • T) T (by rw [Matrix.IsSymm, transpose_smul, hT.eq]) hT (SN hd n) 1
    (ħ := 1) (κ := 2 * Real.pi / bN d n) (ℓ := 1 / ((n:ℝ)+1)) (E := 1) (a := 1) one_pos
    (div_pos Real.two_pi_pos (bN_pos hd n)) (by positivity) one_pos one_pos
    (fun u => permM (permN T hd n u)) (fun u => permM_unitary _)

/-- Its matter is prime oscillators. -/
def primeBallN_prime (hd : 2 ≤ d) (n : ℕ) : PrimeMatter (primeBallN T hT hd n) where
  κ := 2 * Real.pi / bN d n
  κ_pos := div_pos Real.two_pi_pos (bN_pos hd n)
  state := rfl
  boost := rfl

/-- The state after the exchange in frame `u`: independent bits, the link with the last oscillator's
chance, the oscillators having taken in `Q`. -/
theorem state_eq (hd : 2 ≤ d) (n : ℕ) (u : Fin d → ℝ) : ∃ q : SN hd n → ℝ,
    ((primeBallN T hT hd n).σJ u).mat = diagonal (fun x => ((ps (f (y (bN d n) (stop T hd n u))) q x : ℝ) : ℂ)) ∧
    bN d n * ∑ p : SN hd n, (q p - f (bN d n * Real.log (p.1 : ℕ))) * Real.log (p.1 : ℕ) =
      Q (bN d n) (stop T hd n u) := by
  obtain ⟨q, h1, -, h3⟩ := (push (bN d n) (mN hd n) (SN_mem hd n) _ (stop_le T hd n u)).choose_spec
  refine ⟨q, ?_, h3⟩
  rw [(primeBallN T hT hd n).joint u]
  have hρ : (primeBallN T hT hd n).ρ = gibbs (cutEnergy (SN hd n) 1) (bN d n) := by
    have := (prime_wedge_modes (SN hd n) 1 one_pos (div_pos Real.two_pi_pos (bN_pos hd n))).1
    refine this.trans ?_
    congr 1
    have := (bN_pos hd n).ne'; have := Real.pi_ne_zero; field_simp
  rw [hρ]
  show permM (permN T hd n u) * ((maxMixed (Fin 2)).mat ⊗ₖ _) * (permM (permN T hd n u))ᴴ = _
  rw [start, permM_conj]
  congr 1; funext x
  exact congrArg _ (h1 x)

/-- What the links lose in frame `u`: `drop` at the last swap. -/
theorem ball_links (hd : 2 ≤ d) (n : ℕ) (u : Fin d → ℝ) :
    -(primeBallN T hT hd n).deltaS_links u = drop (bN d n) (stop T hd n u) := by
  obtain ⟨q, h, -⟩ := state_eq T hT hd n u
  set r := f (y (bN d n) (stop T hd n u))
  have hm : (margL ((primeBallN T hT hd n).σJ u)).mat = diagonal fun b => ((wt r b : ℝ) : ℂ) := by
    show partialTraceRight ((primeBallN T hT hd n).σJ u).mat = _
    rw [h]; ext a b
    rw [CutStationarity.partialTraceRight_apply]
    by_cases e : a = b
    · subst e
      simp only [diagonal_apply_eq]
      rw [← ps_link r q a]; push_cast; rfl
    · simp [e]
  rw [SectorBall.deltaS_links, Unification.EntanglementSharedStructure.vonNeumannEntropy_diagonal _ _ hm]
  show -(_ - vonNeumannEntropy (maxMixed (Fin 2))) = _
  rw [SectorArea.entropy_maxMixed, Fin.sum_univ_two, drop, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp [wt, r]; ring

/-- `2π` times the charge the matter takes in frame `u`: `Q` at the last swap. -/
theorem ball_charge (hd : 2 ≤ d) (n : ℕ) (u : Fin d → ℝ) :
    2 * Real.pi * (primeBallN T hT hd n).deltaK u = Q (bN d n) (stop T hd n u) := by
  obtain ⟨q, h, hQ⟩ := state_eq T hT hd n u
  have hc := prime_charge _ (primeBallN_prime T hT hd n) u
  have hb := (bN_pos hd n).ne'
  have e1 : ∀ c, ((margM ((primeBallN T hT hd n).σJ u)).mat c c).re =
      ∑ b, ps (f (y (bN d n) (stop T hd n u))) q (b, c) := by
    intro c
    show (partialTraceLeft ((primeBallN T hT hd n).σJ u).mat c c).re = _
    rw [h, CutStationarity.partialTraceLeft_apply]; simp
  have e2 : ∀ c, ((primeBallN T hT hd n).ρ.mat c c).re =
      ∑ b, ps (f 0) (fun p => f (bN d n * Real.log (p.1 : ℕ))) (b, c) := by
    intro c
    have hρ : (primeBallN T hT hd n).ρ = gibbs (cutEnergy (SN hd n) 1) (bN d n) := by
      have := (prime_wedge_modes (SN hd n) 1 one_pos (div_pos Real.two_pi_pos (bN_pos hd n))).1
      refine this.trans ?_
      congr 1
      have := Real.pi_ne_zero; field_simp
    have hs := start (S := SN hd n) (bN d n)
    have hp : partialTraceLeft ((maxMixed (Fin 2)).mat ⊗ₖ (gibbs (cutEnergy (SN hd n) 1) (bN d n)).mat) c c =
        (gibbs (cutEnergy (SN hd n) 1) (bN d n)).mat c c := by
      rw [CutStationarity.partialTraceLeft_kron, (maxMixed (Fin 2)).trace_eq_one, one_smul]
    rw [hρ, ← hp, hs, CutStationarity.partialTraceLeft_apply]; simp
  have e3 : ∀ (r : ℝ) (q : SN hd n → ℝ), ∑ c, (∑ b, ps r q (b, c)) * Real.log (level (SN hd n) 1 c) =
      ∑ p, q p * Real.log (p.1 : ℕ) := by
    intro r q
    rw [← ps_energy r q, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by rw [cutEnergy_eq_log_level]
  rw [hc]
  simp_rw [e1, e2, sub_mul, Finset.sum_sub_distrib, e3]
  rw [← hQ]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  show 2 * Real.pi * (1 / (2 * Real.pi / bN d n) * _) = _
  have := Real.pi_ne_zero
  field_simp

/-- The cuts together. -/
def primeCuts (hd : 2 ≤ d) : Cuts d (fun _ => Fin 2) (fun n => Config (SN hd n) 1) where
  ball := primeBallN T hT hd
  G := (2 * Real.pi) • T
  T := T
  ħ := 1
  η := 1
  G_eq _ := rfl
  T_eq _ := rfl
  ħ_eq _ := rfl
  η_eq _ := div_one _

/-- In a frame with `T(u,u) > 0`, from some cut on, the `area`, `charge` and `spent` errors are at
most `2/(n + 1)`, `3/(n + 1)` and `1/(n + 1)`. -/
theorem errors (hd : 2 ≤ d) {u : Fin d → ℝ} (hpos : 0 < u ⬝ᵥ (T *ᵥ u)) : ∀ᶠ n in atTop,
    |(primeCuts T hT hd).areaErr n u| ≤ 2 * (1 / ((n:ℝ)+1)) ∧
    |(primeCuts T hT hd).chargeErr n u| ≤ 3 * (1 / ((n:ℝ)+1)) ∧
    |(primeCuts T hT hd).waste n u| ≤ 1 / ((n:ℝ)+1) := by
  have ht : Tendsto (fun n => ask T n u) atTop (𝓝 0) := by
    have := ((cN_tendsto hd).mul_const (u ⬝ᵥ (T *ᵥ u))).const_mul (2 * Real.pi)
    simpa [ask] using this
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn
  have hc := cN_pos hd n
  have h0 : 0 < ask T n u := by unfold ask; have := Real.pi_pos; positivity
  have hs := stop_near T hd n u ⟨h0, hn.le⟩
  obtain ⟨w1, w2⟩ := Chain.waste (bN_pos hd n) (stop T hd n u)
  have hL := bN_le (d := d) hd n
  have hL0 : 0 ≤ bN d n * Real.log 2 := by have := bN_pos hd n; positivity
  have hl := ball_links T hT hd n u
  have hq := ball_charge T hT hd n u
  have hpi := Real.pi_gt_three
  set j := stop T hd n u
  set L := bN d n * Real.log 2
  set c := cN d n with hcdef
  have hfj := f_pos (y (bN d n) j)
  have w3 : Q (bN d n) j - drop (bN d n) j ≤ L := by nlinarith
  have hL' : L / c ≤ 1 / ((n:ℝ)+1) := by
    rw [div_le_iff₀ hc]; calc L ≤ _ := hL
      _ = _ := by ring
  rw [abs_le] at hs
  refine ⟨?_, ?_, ?_⟩
  · have e : (primeCuts T hT hd).areaErr n u = (ask T n u - drop (bN d n) j) / c := by
      rw [← hl]
      show ((1:ℝ) * -(-(primeBallN T hT hd n).deltaS_links u / 1) + c *
        (u ⬝ᵥ (((2 * Real.pi) • T + (0:ℝ) • minkowskiMatrix d) *ᵥ u))) / c = _
      rw [zero_smul, add_zero, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ask]; ring
    rw [e, abs_div, abs_of_pos hc]
    calc _ ≤ 2 * L / c := by gcongr; rw [abs_le]; constructor <;> linarith
      _ = 2 * (L / c) := by ring
      _ ≤ _ := by gcongr
  · have e : (primeCuts T hT hd).chargeErr n u = (Q (bN d n) j - ask T n u) / (2 * Real.pi) / c := by
      rw [← hq]
      show ((primeBallN T hT hd n).deltaK u - c * (u ⬝ᵥ (T *ᵥ u) + 0)) / c = _
      rw [ask]; field_simp; ring
    rw [e, abs_div, abs_of_pos hc, abs_div, abs_of_pos Real.two_pi_pos]
    have h3 : |Q (bN d n) j - ask T n u| ≤ 3 * L := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ (3 * L) / 1 / c := by gcongr; linarith
      _ = 3 * (L / c) := by ring
      _ ≤ _ := by gcongr
  · have e : (primeCuts T hT hd).waste n u = (Q (bN d n) j - drop (bN d n) j) / c := by
      have hh := (heat (primeBallN T hT hd n) u).2.1
      have h1 : (primeBallN T hT hd n).ħ = 1 := rfl
      rw [h1, div_one, hq, hl] at hh
      show ((primeBallN T hT hd n).remainder u + (primeBallN T hT hd n).corr u) / c = _
      congr 1; linarith
    rw [e, abs_div, abs_of_pos hc, abs_of_nonneg w2]
    exact (div_le_div_of_nonneg_right w3 hc.le).trans hL'

/-- **The three assumptions can hold together with matter.** For every `d ≥ 2` there is a whole
carrying dust for which `area`, `charge` and `spent` hold and whose matter in every cut is a finite
set of prime oscillators. Its `G` is set to `α T`, so this shows consistency and nothing more. -/
theorem prime_whole (hd : 2 ≤ d) :
    ∃ (S : ℕ → Finset Nat.Primes) (W : Cuts d (fun _ => Fin 2) (fun n => Config (S n) 1)),
      (∀ n, Nonempty (PrimeMatter (W.ball n))) ∧ W.T = dust d ∧
      (¬ ∃ c : ℝ, W.T = c • minkowskiMatrix d) ∧
      Cuts.Vanishes W.areaErr ∧ Cuts.Vanishes W.chargeErr ∧ Cuts.Vanishes W.waste ∧ W.Einstein := by
  have hT := dust_symm d
  have hpos : ∀ u : Fin d → ℝ, IsRestFrame u → 0 < u ⬝ᵥ (dust d *ᵥ u) := by
    intro u hu
    have h0 : 0 < d := by omega
    have e : u ⬝ᵥ (dust d *ᵥ u) = u ⟨0, h0⟩ ^ 2 := by
      simp only [dust, dotProduct, mulVec_diagonal]
      rw [Finset.sum_eq_single (⟨0, h0⟩ : Fin d)]
      · simp; ring
      · intro b _ hb
        have : b.val ≠ 0 := fun h => hb (Fin.ext h)
        simp [this]
      · simp
    have := hu.2
    simp only [timeCoord, dif_pos h0] at this
    rw [e]; positivity
  have lim : ∀ k : ℝ, Tendsto (fun n : ℕ => k * (1 / ((n:ℝ)+1))) atTop (𝓝 0) := fun k => by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul k
  have a : Cuts.Vanishes (primeCuts (dust d) hT hd).areaErr := fun u hu =>
    squeeze_zero_norm' ((errors (dust d) hT hd (hpos u hu)).mono fun n h => h.1) (lim 2)
  have b : Cuts.Vanishes (primeCuts (dust d) hT hd).chargeErr := fun u hu =>
    squeeze_zero_norm' ((errors (dust d) hT hd (hpos u hu)).mono fun n h => h.2.1) (lim 3)
  have c : Cuts.Vanishes (primeCuts (dust d) hT hd).waste := fun u hu =>
    squeeze_zero_norm' ((errors (dust d) hT hd (hpos u hu)).mono fun n h => by simpa using h.2.2) (by simpa using lim 1)
  exact ⟨SN hd, primeCuts (dust d) hT hd, fun n => ⟨primeBallN_prime (dust d) hT hd n⟩, rfl,
    dust_not_vacuum hd, a, b, c, Cuts.einstein _ hd a b c⟩
end Whole
end
end Unification.RegistrationCore.Whole

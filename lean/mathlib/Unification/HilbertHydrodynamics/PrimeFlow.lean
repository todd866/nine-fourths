import Unification.HilbertHydrodynamics
import Unification.PrimePhaseCycles

/-!
Logarithmic phase motion on the Fourier Hilbert sum. The choice of an axis
and a diagonal clock is explicit. A record supported on two distinct prime
frequencies has no exact nonzero return. A second test distinguishes any
diagonal phase motion from the Euler interaction at a physical snapshot.
-/

noncomputable section
namespace HilbertSpine.PrimeFlow

open Unification Unification.Triads Unification.PhaseCascade Unification.RecordAnomaly
open Unification.Primes Unification.PrimePhaseCycles

/-- A signed logarithmic frequency. The zero plane is stationary. -/
def rate (k : Wave) : ℝ :=
  Real.log ((k 2).toNat : ℝ) - Real.log ((-k 2).toNat : ℝ)

def primeWave (p : Nat.Primes) : Wave := ![0, 0, (p.val : ℤ)]

theorem rate_prime (p : Nat.Primes) : rate (primeWave p) = modeEnergy p := by
  have h : (-(p.val : ℤ)).toNat = 0 := by omega
  change Real.log (((p.val : ℤ).toNat : ℕ) : ℝ) - Real.log (((-(p.val : ℤ)).toNat : ℕ) : ℝ) = _
  rw [h, Int.toNat_natCast, Nat.cast_zero, Real.log_zero, sub_zero]
  rfl

def phase (ω : Wave → ℝ) (t : ℝ) (k : Wave) : ℂ :=
  Complex.exp (((-(t * ω k) : ℝ) : ℂ) * Complex.I)

theorem prime_factor (p : Nat.Primes) (t : ℝ) :
    phase rate t (primeWave p) = (p.val : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  unfold phase
  rw [rate_prime, prime_phase_factor]
  simp only [Complex.ofReal_neg, Complex.ofReal_mul]

theorem phase_norm (ω : Wave → ℝ) (t : ℝ) (k : Wave) :
    ‖phase ω t k‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- This action is defined on every square-summable field, with no finite cutoff. -/
def flow (ω : Wave → ℝ) (t : ℝ) (u : Field) : Field :=
  ⟨fun k => phase ω t k • u k, by
    apply memℓp_gen
    simpa only [norm_smul, phase_norm, one_mul] using
      (lp.hasSum_norm (p := 2) (by norm_num) u).summable⟩

theorem flow_zero (ω : Wave → ℝ) (u : Field) : flow ω 0 u = u := by
  apply lp.ext
  funext k
  change phase ω 0 k • u k = u k
  simp [phase]

theorem flow_add (ω : Wave → ℝ) (s t : ℝ) (u : Field) :
    flow ω (s + t) u = flow ω s (flow ω t u) := by
  apply lp.ext
  funext k
  change phase ω (s+t) k • u k = phase ω s k • phase ω t k • u k
  rw [smul_smul]
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 2
  ring

theorem norm_preserved (ω : Wave → ℝ) (t : ℝ) (u : Field) : ‖flow ω t u‖ = ‖u‖ := by
  have h : (fun k => ‖flow ω t u k‖ ^ 2) = (fun k => ‖u k‖ ^ 2) := by
    funext k
    change ‖phase ω t k • u k‖ ^ 2 = _
    rw [norm_smul, phase_norm, one_mul]
  have hs : HasSum (fun k => ‖u k‖ ^ 2) (‖flow ω t u‖ ^ 2) := by
    have e := energy (flow ω t u)
    simp only [mode_norm] at e
    rw [h] at e
    exact e
  have hu : HasSum (fun k => ‖u k‖ ^ 2) (‖u‖ ^ 2) := by
    simpa only [mode_norm] using energy u
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hs.unique hu)

theorem admissible {u : Field} (hu : physical u) (t : ℝ) : physical (flow rate t u) := by
  have hn (k : Wave) : phase rate t (-k) = starRingEnd ℂ (phase rate t k) := by
    have ho : rate (-k) = -rate k := by
      unfold rate
      rw [Pi.neg_apply, neg_neg, neg_sub]
    unfold phase
    rw [ho, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    congr 1
    ring
  constructor
  · intro k
    have h : kDot k (coeff u k) = 0 := hu.1 k
    change kDot k (phase rate t k • coeff u k) = 0
    rw [kDot_smul, h, mul_zero]
  · intro k
    have h : coeff u (-k) = vecConj (coeff u k) := hu.2 k
    change phase rate t (-k) • coeff u (-k) = vecConj (phase rate t k • coeff u k)
    rw [vecConj_smul, h, hn]

private theorem turn {u : Field} {t : ℝ} (hr : flow rate t u = u)
    (p : Nat.Primes) (hp : u (primeWave p) ≠ 0) :
    ∃ n : ℤ, t * modeEnergy p = 2 * Real.pi * n := by
  have h : phase rate t (primeWave p) = 1 := by
    apply smul_left_injective ℂ hp
    change phase rate t (primeWave p) • u (primeWave p) = (1 : ℂ) • u (primeWave p)
    rw [one_smul]
    exact congrArg (fun v : Field => v (primeWave p)) hr
  rw [phase, rate_prime] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hi := congrArg Complex.im hn
  simp [Complex.mul_im, Complex.mul_re] at hi
  refine ⟨-n, ?_⟩
  push_cast
  nlinarith

/-- Two populated prime modes prevent a nonzero exact return even when all
other coefficients are arbitrary. This concerns the full coherent record. -/
theorem no_record_return {u : Field} {p q : Nat.Primes} (hpq : p ≠ q)
    (hp : u (primeWave p) ≠ 0) (hq : u (primeWave q) ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    records (flow rate t u) ≠ records u := by
  intro same
  have hr := records_injective same
  obtain ⟨a, ha⟩ := turn hr p hp
  obtain ⟨b, hb⟩ := turn hr q hq
  exact no_common_period hpq ht ⟨a, b, ha, hb⟩

def sample (T : Truncation) (u : Field) : ModeField T := fun k => coeff u k.val

theorem constant_enstrophy (T : Truncation) (ω : Wave → ℝ) (u : Field) (t : ℝ) :
    galerkinEnstrophy T (sample T (flow ω t u)) = galerkinEnstrophy T (sample T u) := by
  have h (k : T.K) : modeNormSq (sample T (flow ω t u) k) = modeNormSq (sample T u k) := by
    unfold modeNormSq
    refine Finset.sum_congr rfl fun j _ => ?_
    change Complex.normSq (phase ω t k.val * u k.val j) = Complex.normSq (u k.val j)
    rw [Complex.normSq_eq_norm_sq, norm_mul, phase_norm, one_mul, Complex.normSq_eq_norm_sq]
  simp only [galerkinEnstrophy, h]

/-- At one physical field no assignment of scalar angular frequencies,
including the signed prime logarithms, generates the Euler tangent on the
six-mode projection. This leaves coupled and nonlinear oscillators open. -/
theorem diagonal_obstruction :
    ∃ u : Field, physical u ∧ production u = 2 ∧ ∀ ω : Wave → ℝ,
      ¬ HasDerivAt (fun t => sample witnessTrunc (flow ω t u))
        (-navierQuad witnessTrunc (sample witnessTrunc u) (sample witnessTrunc u)) 0 := by
  obtain ⟨u, hu, _, hp, _⟩ := phase_test
  refine ⟨u, hu, hp, ?_⟩
  intro ω hd
  let w := fun t => sample witnessTrunc (flow ω t u)
  have hw : w 0 = sample witnessTrunc u := by simp [w, flow_zero]
  have hi : IsIncomp witnessTrunc (w 0) := by
    rw [hw]
    exact fun k => hu.1 k.val
  have hr : IsReal witnessTrunc (w 0) := by
    rw [hw]
    exact fun k => hu.2 k.val
  have hz : viscousTerm witnessTrunc 0 (w 0) = 0 := by funext k; simp [viscousTerm]
  have he := galerkin_enstrophy_hasDerivAt witnessTrunc 0 hi hr (u := w) (t := 0)
    (by rw [hz, add_zero, hw]; exact hd)
  rw [zero_mul, sub_zero, ← enstrophyProduction_eq_vortexStretching witnessTrunc hi hr, hw] at he
  have hc : (fun t => galerkinEnstrophy witnessTrunc (w t)) =
      (fun _ : ℝ => galerkinEnstrophy witnessTrunc (sample witnessTrunc u)) :=
    funext (constant_enstrophy witnessTrunc ω u)
  rw [hc] at he
  have h : production u = 0 := he.unique (hasDerivAt_const _ _)
  linarith

/-- A diagonal clock rotates the cubic cross term by the sum of its
three angular frequencies. No closure or incompressibility is needed here. -/
theorem transfer_phase (T : Truncation) (u : Field) (ω : Wave → ℝ)
    (s : ℝ) (e : Triple T) :
    interference T (sample T (flow ω s u)) e 1 0 =
      Complex.exp (((-(s * (ω e.1.val + ω e.2.1.val + ω e.2.2.val)) : ℝ) : ℂ) * Complex.I)
      * interference T (sample T u) e 1 0 := by
  have h (k : T.K) : sample T (flow ω s u) k = phase ω s k.val • sample T u k := rfl
  rw [cross_term, cross_term, h, h, h, kDot_smul, cDot_smul_left, cDot_smul_right]
  have he : Complex.exp (((-(s * (ω e.1.val + ω e.2.1.val + ω e.2.2.val)) : ℝ) : ℂ) *
      Complex.I) = phase ω s e.1.val * phase ω s e.2.1.val * phase ω s e.2.2.val := by
    unfold phase
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  ring

private theorem positive_rate (k : Wave) (n : ℕ) (hk : k 2 = (n : ℤ)) :
    rate k = Real.log n := by
  have hn : (-(n : ℤ)).toNat = 0 := by omega
  unfold rate
  rw [hk, hn, Int.toNat_natCast, Nat.cast_zero, Real.log_zero, sub_zero]

/-- For a closed triad with two positive axial indices at least two, the
logarithmic detuning vanishes precisely at 2 + 2 = 4. This does not assert
that a geometrically resonant triad has a nonzero coupling coefficient. -/
theorem resonance {p q r : Wave} (hc : p + q + r = 0)
    {n m : ℕ} (hp : p 2 = (n : ℤ)) (hq : q 2 = (m : ℤ)) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    rate p + rate q + rate r = 0 ↔ n = 2 ∧ m = 2 := by
  have hr : r = -(p + q) := eq_neg_of_add_eq_zero_right hc
  have hsum : (p + q) 2 = ((n + m : ℕ) : ℤ) := by
    rw [Pi.add_apply, hp, hq, Nat.cast_add]
  have ho : rate (-(p + q)) = -rate (p + q) := by
    unfold rate
    rw [Pi.neg_apply, neg_neg, neg_sub]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [hr, ho, positive_rate p n hp, positive_rate q m hq, positive_rate _ _ hsum,
    ← sub_eq_add_neg, sub_eq_zero, ← Real.log_mul hn'.ne' hm'.ne', Nat.cast_add]
  constructor
  · intro h
    have hprod := Real.log_injOn_pos (Set.mem_Ioi.mpr (mul_pos hn' hm'))
      (Set.mem_Ioi.mpr (add_pos hn' hm')) h
    have heq : n * m = n + m := by exact_mod_cast hprod
    have ha : 2 * m ≤ n * m := Nat.mul_le_mul_right m hn
    have hb : n * 2 ≤ n * m := Nat.mul_le_mul_left n hm
    have hnm : n = m := by omega
    subst m
    have htwo : n = 2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by omega)
    exact ⟨htwo, htwo⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

end HilbertSpine.PrimeFlow

#print axioms HilbertSpine.PrimeFlow.rate_prime
#print axioms HilbertSpine.PrimeFlow.prime_factor
#print axioms HilbertSpine.PrimeFlow.phase_norm
#print axioms HilbertSpine.PrimeFlow.flow_zero
#print axioms HilbertSpine.PrimeFlow.flow_add
#print axioms HilbertSpine.PrimeFlow.norm_preserved
#print axioms HilbertSpine.PrimeFlow.admissible
#print axioms HilbertSpine.PrimeFlow.no_record_return
#print axioms HilbertSpine.PrimeFlow.constant_enstrophy
#print axioms HilbertSpine.PrimeFlow.diagonal_obstruction
#print axioms HilbertSpine.PrimeFlow.transfer_phase
#print axioms HilbertSpine.PrimeFlow.resonance

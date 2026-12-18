import Unification.HilbertHydrodynamics.ShearSector
import Unification.RecordAnomaly

/-!
# Equal spectra, equal low complex coefficients, opposite viscous energy slopes

The instrument retains every complex velocity coefficient through squared
wavenumber five and every individual modal energy. Only the sign at the
higher ray and its conjugate changes. The sign convention for the equation
is the one in FilteredBalance.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.Triads Unification.PrimeOrbitStates OrbitSector
open Unification.PhaseCascade Unification.RecordAnomaly
open scoped ComplexConjugate

def packet (y : ℝ) : State :=
  lp.single (E := fun _ : ℕ => ℂ) 2 2 1 + lp.single (E := fun _ : ℕ => ℂ) 2 4 y

theorem packet_at (y : ℝ) (n : ℕ) :
    packet y n = (if n = 2 then 1 else 0) + (if n = 4 then (y : ℂ) else 0) := by
  simp [packet, lp.single_apply, Pi.single_apply]

theorem off_high (y : ℝ) (k : Wave) (h : k ≠ ray 4) :
    positive (packet (-y)) k = positive (packet y) k := by
  by_cases hk : k ∈ Set.range ray
  · obtain ⟨n,rfl⟩ := hk
    have hn : n ≠ 4 := fun e => h (congrArg ray e)
    simp [positive_at, packet_at, hn]
  · rw [positive_off _ hk, positive_off _ hk]

theorem flip (b y : ℝ) (k : Wave) :
    velocity b (packet (-y)) k =
      if k = ray 4 ∨ k = -ray 4 then -velocity b (packet y) k
      else velocity b (packet y) k := by
  split
  next h =>
    have e (a : ℝ) : signal (packet a) (-ray 4) = a := by
      simp [signal, positive_off _ (separated 4), positive_at, packet_at]
    have f (a : ℝ) : signal (packet a) (ray 4) = a := by simp [signal_at, packet_at]
    have s : shear b (ray 4) = 0 := shear_off b (Or.inr (by decide))
    have t : shear b (-ray 4) = 0 := shear_off b (Or.inr (by decide))
    rcases h with rfl | rfl <;> funext i <;> fin_cases i <;> simp [velocity, s, t, e, f]
  next h =>
    have h₁ : k ≠ ray 4 := fun e => h (.inl e)
    have h₂ : -k ≠ ray 4 := fun e => h (.inr (neg_eq_iff_eq_neg.mp e))
    simp only [velocity, signal, off_high y k h₁, off_high y (-k) h₂]

def record (T : Truncation) (u : ModeField T) :=
  (lowPass T 5 u, fun k => modeNormSq (u k))

theorem same_record (T : Truncation) (b y : ℝ) :
    record T (field T b (packet (-y))) = record T (field T b (packet y)) := by
  apply Prod.ext
  · funext k
    change lowPass T 5 _ k = lowPass T 5 _ k
    unfold lowPass field
    rw [flip]
    by_cases h : k.val = ray 4 ∨ k.val = -ray 4
    · have hw : waveNormSq k.val = 17 := by
        rcases h with h | h <;> rw [h] <;> decide
      norm_num [hw]
    · rw [ite_eq_right h]
  · funext k
    change modeNormSq (velocity b (packet (-y)) k.val) = modeNormSq (velocity b (packet y) k.val)
    rw [flip]
    split
    · simp [modeNormSq]
    · rfl

def rhs (T : Truncation) (ν : ℝ) (u : ModeField T) :=
  -navierQuad T u u + viscousTerm T ν u

def slope (T : Truncation) (ν : ℝ) (k : T.K) (u : ModeField T) : ℝ :=
  (cDot (vecConj (u k)) (rhs T ν u k)).re

theorem slope_derivative (T : Truncation) (ν : ℝ) (k : T.K)
    {v : ℝ → ModeField T} {t : ℝ} (hv : HasDerivAt v (rhs T ν (v t)) t) :
    HasDerivAt (fun s => modeNormSq (v s k) / 2) (slope T ν k (v t)) t := by
  have hk : HasDerivAt (fun s => v s k) (rhs T ν (v t) k) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T.K => Vec3C) k).hasFDerivAt.comp_hasDerivAt t hv
  convert (modeNormSq_hasDerivAt hk).div_const 2 using 1
  unfold slope
  ring

theorem low_slope (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) (b y ν : ℝ) :
    slope T ν ⟨ray 2, hl⟩ (field T b (packet y)) = -b * y - 5 * ν := by
  have he := ray_equation T hc b (packet y) 0 hl
  have hs : shear b (ray 2) = 0 := shear_off b (Or.inr (by decide))
  have hw : waveNormSq (ray 2) = 5 := by decide
  have h0 : along T b (packet y) 0 = 0 := by
    unfold along
    split
    · funext i
      fin_cases i <;> norm_num [packet_at]
    · rfl
  change navierQuad T _ _ ⟨ray 2, hl⟩ = along T b (packet y) 4 - along T b (packet y) 0 at he
  rw [h0, sub_zero] at he
  unfold slope rhs
  rw [Pi.add_apply, Pi.neg_apply, he]
  simp [viscousTerm, field, velocity, along, cDot, vecConj, Fin.sum_univ_succ, hw, hs, hh,
    signal_at, packet_at, Complex.real_smul]
  ring

theorem opposite (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) {b ν : ℝ} (hn : 0 ≤ ν) (hb : 5 * ν < b) :
    0 < slope T ν ⟨ray 2, hl⟩ (field T b (packet (-1))) ∧
    slope T ν ⟨ray 2, hl⟩ (field T b (packet 1)) < 0 := by
  rw [low_slope T hc hl hh, low_slope T hc hl hh]
  constructor <;> linarith

/-- Even access to the entire modal energy spectrum and the low complex
field at one instant cannot decide whether the low mode is gaining energy. -/
theorem no_forecast (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) (ν : ℝ) (hn : 0 ≤ ν) :
    ¬ ∃ predict : ModeField T × (T.K → ℝ) → Prop, ∀ u : ModeField T,
      IsIncomp T u → IsReal T u →
      (predict (record T u) ↔ 0 < slope T ν ⟨ray 2, hl⟩ u) := by
  rintro ⟨predict, hp⟩
  let b := 5 * ν + 1
  obtain ⟨hu, hd⟩ := opposite T hc hl hh hn (show 5 * ν < b by unfold b; linarith)
  have h := (hp _ (solenoidal T b _) (real_field T b _)).mpr hu
  rw [same_record] at h
  exact (not_lt_of_ge hd.le) ((hp _ (solenoidal T b _) (real_field T b _)).mp h)

/-- A single intensity that mixes the two incoming coefficients before
comparison with the outgoing one. -/
def mixed (a x y : ℂ) := Complex.normSq (a * x + Complex.I * y)

def cue (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K) (hh : ray 4 ∈ T.K)
    (u : ModeField T) :=
  mixed (u ⟨carrier, hc⟩ 1) (u ⟨ray 2, hl⟩ 0) (u ⟨ray 4, hh⟩ 0)

theorem mixed_invariant {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (a x y : ℂ) :
    mixed (p * a) (q * x) ((p * q) * y) = mixed a x y := by
  unfold mixed
  rw [show p * a * (q * x) + Complex.I * (p * q * y) =
      (p * q) * (a * x + Complex.I * y) by ring, map_mul, Complex.normSq_eq_norm_sq (p * q)]
  simp [hp, hq]

theorem translation_invariant (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) (u : ModeField T) (r : Fin 3 → ℝ) :
    cue T hc hl hh (translate T r u) = cue T hc hl hh u := by
  have h : phaseFactor (ray 4) r = phaseFactor carrier r * phaseFactor (ray 2) r := by
    rw [← phaseFactor_add, show carrier + ray 2 = ray 4 from sub_eq_zero.mp closes]
  have norm (k : Wave) : ‖phaseFactor k r‖ = 1 := by
    rw [phaseFactor, mul_comm, Complex.norm_exp_ofReal_mul_I]
  simp only [cue, translate, Pi.smul_apply, smul_eq_mul, h]
  exact mixed_invariant (norm carrier) (norm (ray 2)) _ _ _

theorem cue_value (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) (b y : ℝ) :
    cue T hc hl hh (field T b (packet y)) = (b + y) ^ 2 := by
  have s : shear b carrier = Complex.I * b := by
    simp [shear, show carrier ≠ -carrier by decide]
  simp [cue, mixed, field, velocity, signal_at, packet_at, s, Complex.normSq_apply]
  ring

theorem recovered (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) (b y ν : ℝ) :
    slope T ν ⟨ray 2, hl⟩ (field T b (packet y)) =
      (b ^ 2 + y ^ 2 - cue T hc hl hh (field T b (packet y))) / 2 - 5 * ν := by
  rw [cue_value, low_slope T hc hl hh]
  ring

theorem clock_invariant (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) (u : ModeField T) (t : ℝ) :
    cue T hc hl hh (fun k => PrimeFlow.phase PrimeFlow.rate t k.val • u k) =
    cue T hc hl hh u := by
  have hneg : PrimeFlow.rate (-ray 4) = -PrimeFlow.rate (ray 4) := by
    simp only [PrimeFlow.rate, Pi.neg_apply, neg_neg, neg_sub]
  have ht := tuned
  rw [hneg] at ht
  have h : PrimeFlow.phase PrimeFlow.rate t (ray 4) =
      PrimeFlow.phase PrimeFlow.rate t carrier * PrimeFlow.phase PrimeFlow.rate t (ray 2) := by
    unfold PrimeFlow.phase
    rw [← Complex.exp_add, show PrimeFlow.rate (ray 4) =
      PrimeFlow.rate carrier + PrimeFlow.rate (ray 2) by linarith]
    congr 1
    push_cast
    ring
  simp only [cue, Pi.smul_apply, smul_eq_mul, h]
  exact mixed_invariant (PrimeFlow.phase_norm _ _ _) (PrimeFlow.phase_norm _ _ _) _ _ _

/-- The decoder uses two ordinary component intensities, one mixed
intensity and the viscosity. It has no access to the hidden sign. -/
def forecast (ν h l m : ℝ) := (h + l - m) / 2 - 5 * ν

theorem forecast_exact (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) (b y ν : ℝ) :
    let u := field T b (packet y)
    forecast ν (Complex.normSq (u ⟨carrier, hc⟩ 1))
      (Complex.normSq (u ⟨ray 4, hh⟩ 0)) (cue T hc hl hh u) =
        slope T ν ⟨ray 2, hl⟩ u := by
  have h : shear b carrier = Complex.I * b := by
    simp [shear, show carrier ≠ -carrier by decide]
  dsimp only
  rw [recovered T hc hl hh]
  simp [forecast, field, velocity, h, signal_at, packet_at, Complex.normSq_apply, sq]

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.packet_at
#print axioms HilbertSpine.ShearSector.off_high
#print axioms HilbertSpine.ShearSector.flip
#print axioms HilbertSpine.ShearSector.same_record
#print axioms HilbertSpine.ShearSector.slope_derivative
#print axioms HilbertSpine.ShearSector.low_slope
#print axioms HilbertSpine.ShearSector.opposite
#print axioms HilbertSpine.ShearSector.no_forecast
#print axioms HilbertSpine.ShearSector.mixed_invariant
#print axioms HilbertSpine.ShearSector.translation_invariant
#print axioms HilbertSpine.ShearSector.cue_value
#print axioms HilbertSpine.ShearSector.recovered
#print axioms HilbertSpine.ShearSector.clock_invariant
#print axioms HilbertSpine.ShearSector.forecast_exact

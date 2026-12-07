import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Exact multiplication modulo `q^6`. Removing the leading `q` from the
discriminant makes inversion a triangular integer recurrence. -/

namespace Unification.Moonshine

open scoped ArithmeticFunction.sigma MatrixGroups
open PowerSeries ModularForm EisensteinSeries UpperHalfPlane

/-- Six coefficients in ascending degree, with arithmetic modulo `q^6`. -/
structure QJet (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  c5 : R
  deriving DecidableEq

namespace QJet

private def one [One R] [Zero R] : QJet R := ⟨1, 0, 0, 0, 0, 0⟩

instance [One R] [Zero R] : One (QJet R) := ⟨one⟩

private def sub [Sub R] (a b : QJet R) : QJet R :=  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3,
    a.c4 - b.c4, a.c5 - b.c5⟩

instance [Sub R] : Sub (QJet R) := ⟨sub⟩

private def mul [Semiring R] (a b : QJet R) : QJet R :=
    ⟨a.c0 * b.c0,
     a.c0 * b.c1 + a.c1 * b.c0,
     a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0,
     a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0,
     a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0,
     a.c0 * b.c5 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1 + a.c5 * b.c0⟩

instance [Semiring R] : Mul (QJet R) := ⟨mul⟩

instance [Semiring R] : Pow (QJet R) ℕ := ⟨fun a n ↦ npowRec n a⟩

def q [Zero R] [One R] : QJet R := ⟨0, 1, 0, 0, 0, 0⟩

def scale [Mul R] (r : R) (a : QJet R) : QJet R :=
  ⟨r * a.c0, r * a.c1, r * a.c2, r * a.c3, r * a.c4, r * a.c5⟩

/-- The inverse recurrence for a jet with constant coefficient one. -/
def invUnit (a : QJet ℤ) : QJet ℤ :=
  let b1 := -a.c1
  let b2 := -(a.c1 * b1 + a.c2)
  let b3 := -(a.c1 * b2 + a.c2 * b1 + a.c3)
  let b4 := -(a.c1 * b3 + a.c2 * b2 + a.c3 * b1 + a.c4)
  let b5 := -(a.c1 * b4 + a.c2 * b3 + a.c3 * b2 + a.c4 * b1 + a.c5)
  ⟨1, b1, b2, b3, b4, b5⟩

theorem mul_invUnit (a : QJet ℤ) (ha : a.c0 = 1) : a * a.invUnit = 1 := by
  cases a
  simp only at ha
  subst_vars
  change mul _ (invUnit _) = one
  simp only [mul, invUnit, one, QJet.mk.injEq]
  constructor <;> [rfl; exact ⟨by ring, by ring, by ring, by ring, by ring⟩]

noncomputable def ofSeries [Semiring R] (s : PowerSeries R) : QJet R :=
  ⟨s.coeff 0, s.coeff 1, s.coeff 2, s.coeff 3, s.coeff 4, s.coeff 5⟩

theorem ofSeries_mul [Semiring R] (s t : PowerSeries R) :
    ofSeries (s * t) = ofSeries s * ofSeries t := by
  change ofSeries (s * t) = mul (ofSeries s) (ofSeries t)
  simp only [ofSeries, mul, PowerSeries.coeff_mul,
    Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_cons,
    Finset.sum_map, Finset.sum_singleton, Function.Embedding.coe_prodMap, Prod.map_apply,
    Function.Embedding.coeFn_mk, Function.Embedding.refl_apply, add_assoc]

theorem ofSeries_pow [Semiring R] (s : PowerSeries R) (n : ℕ) :
    ofSeries (s ^ n) = ofSeries s ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    change ofSeries (1 : PowerSeries R) = one
    simp [ofSeries, one, coeff_one]
  | succ n ih =>
    rw [pow_succ, ofSeries_mul, ih]
    rfl

theorem ofSeries_sub [Ring R] (s t : PowerSeries R) :
    ofSeries (s - t) = ofSeries s - ofSeries t := by
  change ofSeries (s - t) = sub (ofSeries s) (ofSeries t)
  simp [ofSeries, sub]

theorem ofSeries_smul [CommRing R] (r : R) (s : PowerSeries R) :
    ofSeries (r • s) = (ofSeries s).scale r := by
  simp [ofSeries, scale, smul_eq_mul]

end QJet

/-- The integer jet of `1 + 240 ∑_{n ≥ 1} σ₃(n) q^n`. -/
def e4Jet : QJet ℤ :=
  ⟨1, 240 * σ 3 1, 240 * σ 3 2, 240 * σ 3 3, 240 * σ 3 4, 240 * σ 3 5⟩

/-- The first five factors suffice modulo `q^6`. -/
def deltaUnitJet : QJet ℤ :=
  let q : QJet ℤ := QJet.q
  (1 - q) ^ 24 * (1 - q ^ 2) ^ 24 * (1 - q ^ 3) ^ 24 *
    (1 - q ^ 4) ^ 24 * (1 - q ^ 5) ^ 24

/-- The discriminant `q ∏_{n ≥ 1} (1 - q^n)^24`, modulo `q^6`. -/
def deltaJet : QJet ℤ := QJet.q * deltaUnitJet

/-- The jet of `q j(q)`, with the pole shifted by one. -/
def qjJet : QJet ℤ := e4Jet ^ 3 * deltaUnitJet.invUnit

private theorem e4Jet_value : e4Jet = ⟨1, 240, 2160, 6720, 17520, 30240⟩ := by decide

private theorem deltaUnitJet_value :
    deltaUnitJet = ⟨1, -24, 252, -1472, 4830, -6048⟩ := by decide

theorem deltaJet_value : deltaJet = ⟨0, 1, -24, 252, -1472, 4830⟩ := by
  rw [deltaJet, deltaUnitJet_value]
  decide

theorem qjJet_division : deltaUnitJet * qjJet = e4Jet ^ 3 := by
  rw [qjJet, deltaUnitJet_value, e4Jet_value]
  decide

/-- The Laurent coefficients from the pole through `q^3`, in order. -/
theorem j_coefficients :
    qjJet.c0 = 1 ∧ qjJet.c1 = 744 ∧ qjJet.c2 = 196884 ∧
      qjJet.c3 = 21493760 ∧ qjJet.c4 = 864299970 := by
  rw [qjJet, deltaUnitJet_value, e4Jet_value]
  decide

/-- Mathlib's analytic Eisenstein series has this same integer jet. -/
theorem analytic_e4_jet :
    QJet.ofSeries (qExpansion 1 E₄) = (⟨1, 240, 2160, 6720, 17520, 30240⟩ : QJet ℂ) := by
  have h (n : ℕ) : (qExpansion 1 E₄).coeff n =
      if n = 0 then 1 else (240 : ℂ) * (σ 3 n : ℕ) := by
    rw [E_qExpansion_coeff (by decide : 3 ≤ 4) (by decide : Even 4)]
    norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]
  have hs : σ 3 1 = 1 ∧ σ 3 2 = 9 ∧ σ 3 3 = 28 ∧ σ 3 4 = 73 ∧ σ 3 5 = 126 := by decide
  norm_num [-coeff_zero_eq_constantCoeff, QJet.ofSeries, h, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]

private theorem analytic_e6_jet :
    QJet.ofSeries (qExpansion 1 E₆) =
      (⟨1, -504, -16632, -122976, -532728, -1575504⟩ : QJet ℂ) := by
  have h (n : ℕ) : (qExpansion 1 E₆).coeff n =
      if n = 0 then 1 else (-504 : ℂ) * (σ 5 n : ℕ) := by
    rw [E_qExpansion_coeff (by decide : 3 ≤ 6) (by decide : Even 6)]
    norm_num [show bernoulli 6 = 1 / 42 by decide +kernel]
  have hs : σ 5 1 = 1 ∧ σ 5 2 = 33 ∧ σ 5 3 = 244 ∧ σ 5 4 = 1057 ∧ σ 5 5 = 3126 := by decide
  norm_num [-coeff_zero_eq_constantCoeff, QJet.ofSeries, h, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]

private theorem analytic_e4_cube_jet :
    QJet.ofSeries (qExpansion 1 E₄ ^ 3) =
      (⟨1, 720, 179280, 16954560, 396974160, 4632858720⟩ : QJet ℂ) := by
  rw [QJet.ofSeries_pow, analytic_e4_jet]
  let a : QJet ℂ := ⟨1, 240, 2160, 6720, 17520, 30240⟩
  change QJet.mul (QJet.mul (QJet.mul QJet.one a) a) a = _
  norm_num [a, QJet.mul, QJet.one]

private theorem analytic_e6_square_jet :
    QJet.ofSeries (qExpansion 1 E₆ ^ 2) =
      (⟨1, -1008, 220752, 16519104, 399517776, 4624512480⟩ : QJet ℂ) := by
  rw [QJet.ofSeries_pow, analytic_e6_jet]
  let b : QJet ℂ := ⟨1, -504, -16632, -122976, -532728, -1575504⟩
  change QJet.mul (QJet.mul QJet.one b) b = _
  norm_num [b, QJet.mul, QJet.one]

/-- The discriminant jet agrees with the analytic q-expansion, via the
weight-twelve identity `Δ = (E₄³ - E₆²)/1728`. -/
theorem analytic_delta_jet :
    QJet.ofSeries (qExpansion 1 discriminant) = (⟨0, 1, -24, 252, -1472, 4830⟩ : QJet ℂ) := by
  have h := congrArg
    (qExpansionAlgHom 1 one_pos one_mem_strictPeriods_SL)
    discriminant_eq_E₄_cube_sub_E₆_sq_graded
  simp only [map_smul, map_sub, map_pow, qExpansionAlgHom_apply] at h
  change qExpansion 1 discriminant = (1 / 1728 : ℂ) •
    (qExpansion 1 E₄ ^ 3 - qExpansion 1 E₆ ^ 2) at h
  rw [h, QJet.ofSeries_smul, QJet.ofSeries_sub, analytic_e4_cube_jet, analytic_e6_square_jet]
  change QJet.scale _ (QJet.sub _ _) = _
  norm_num [QJet.scale, QJet.sub]

/-- The Mathlib discriminant expansion with its leading `q` removed. -/
noncomputable def analyticDeltaUnit : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (qExpansion 1 discriminant).coeff (n + 1)

theorem analytic_delta_shift : qExpansion 1 discriminant = X * analyticDeltaUnit := by
  have hz : (qExpansion 1 discriminant).coeff 0 = 0 := congrArg QJet.c0 analytic_delta_jet
  simpa [analyticDeltaUnit, ← coeff_zero_eq_constantCoeff, hz] using
    eq_X_mul_shift_add_const (qExpansion 1 discriminant)

/-- The regular formal series of `q j` formed from Mathlib's analytic q-expansions. -/
noncomputable def analyticQJ : PowerSeries ℂ :=
  qExpansion 1 E₄ ^ 3 * invOfUnit analyticDeltaUnit 1

theorem analytic_qj_division :
    analyticDeltaUnit * analyticQJ = qExpansion 1 E₄ ^ 3 := by
  have h : constantCoeff analyticDeltaUnit = (1 : ℂˣ) := by
    rw [← coeff_zero_eq_constantCoeff, analyticDeltaUnit, coeff_mk]
    exact congrArg QJet.c1 analytic_delta_jet
  rw [analyticQJ, mul_left_comm, mul_invOfUnit _ _ h, mul_one]

/-- The first five coefficients of the regular series agree with the integer computation. -/
theorem analytic_j_coefficients :
    analyticQJ.coeff 0 = 1 ∧ analyticQJ.coeff 1 = 744 ∧ analyticQJ.coeff 2 = 196884 ∧
      analyticQJ.coeff 3 = 21493760 ∧ analyticQJ.coeff 4 = 864299970 := by
  have hd := analytic_delta_jet
  simp only [QJet.ofSeries, QJet.mk.injEq] at hd
  obtain ⟨_, d1, d2, d3, d4, d5⟩ := hd
  have hu : QJet.ofSeries analyticDeltaUnit =
      ⟨1, -24, 252, -1472, 4830, (qExpansion 1 discriminant).coeff 6⟩ := by
    simp only [QJet.ofSeries, analyticDeltaUnit, coeff_mk, QJet.mk.injEq, and_true]
    exact ⟨d1, d2, d3, d4, d5⟩
  have h := congrArg QJet.ofSeries analytic_qj_division
  rw [QJet.ofSeries_mul, hu, analytic_e4_cube_jet] at h
  change QJet.mul _ _ = _ at h
  simp only [QJet.mul, QJet.ofSeries, QJet.mk.injEq, one_mul] at h
  obtain ⟨h0, h1, h2, h3, h4, _⟩ := h
  have c1 : analyticQJ.coeff 1 = 744 := by rw [h0] at h1; linear_combination h1
  have c2 : analyticQJ.coeff 2 = 196884 := by rw [h0, c1] at h2; linear_combination h2
  have c3 : analyticQJ.coeff 3 = 21493760 := by rw [h0, c1, c2] at h3; linear_combination h3
  have c4 : analyticQJ.coeff 4 = 864299970 := by rw [h0, c1, c2, c3] at h4; linear_combination h4
  exact ⟨h0, c1, c2, c3, c4⟩

#print axioms QJet.mul_invUnit
#print axioms QJet.ofSeries_mul
#print axioms QJet.ofSeries_pow
#print axioms QJet.ofSeries_sub
#print axioms QJet.ofSeries_smul
#print axioms e4Jet_value
#print axioms deltaUnitJet_value
#print axioms deltaJet_value
#print axioms qjJet_division
#print axioms j_coefficients
#print axioms analytic_e4_jet
#print axioms analytic_e6_jet
#print axioms analytic_e4_cube_jet
#print axioms analytic_e6_square_jet
#print axioms analytic_delta_jet
#print axioms analytic_delta_shift
#print axioms analytic_qj_division
#print axioms analytic_j_coefficients

end Unification.Moonshine

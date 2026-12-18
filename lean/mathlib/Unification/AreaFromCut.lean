import Unification.LedgerFromRecords
import Unification.EntanglementSharedStructure

/-!
# From crossing bonds to cell erasures

A cut exposes one index per crossing link. We work with the two contracted
halves of the network, so internal links only affect their matrix entries.
The coefficient rank is `sharedDim`, identified with `Quantum.schmidtRank`
by `sharedDim_coefficients`. Entropy is that of the reduced density matrix.

THESIS. Interpreting a crossing bond of dimension `2^b` as a uniform cell
requires saturation. Identifying erased cells with a geometric area change
is a further input. In particular, a fixed cell area on *all* rescalings of
null vectors forces zero change, as shown by `counts_vanish`. We count only
on the finite fan. The ledger extends to the cone by quadraticity.
-/

namespace Unification.AreaFromCut

open Matrix EntanglementSharedStructure MeasurementAsErasure
open Jacobson MeasuredSpacetime LedgerFromRecords Landauer

noncomputable section

section Cut

variable {V : Type} (links : Finset (V × V)) (side : V → Bool)

/-- Each undirected link is listed in one orientation. -/
def crossing : Finset (V × V) :=
  links.filter fun e => side e.1 ≠ side e.2

/-- An assignment of a local basis label to each exposed bond. -/
abbrev Labels (D : ℕ) := ↥(crossing links side) → Fin D

variable [DecidableEq V] {A B : Type} [Fintype A] [Fintype B] (D : ℕ)

/-- The two halves contracted separately, leaving only the crossing indices
open. Matrix multiplication sums over all common assignments. -/
def BondState (C : Matrix A B ℂ) : Prop :=
  ∃ (L : Matrix A (Labels links side D) ℂ) (R : Matrix (Labels links side D) B ℂ),
    C = L * R

omit [Fintype A] [Fintype B] in
/-- Arbitrary pair matrices on crossing links and arbitrary internal
amplitudes on either side give a bond factorization. The common assignment
in the sum is selected by the right endpoint labels. -/
theorem link_pairs (P : ↥(crossing links side) → Matrix (Fin D) (Fin D) ℂ)
    (u : A → ℂ) (v : B → ℂ) :
    BondState links side D
      (Matrix.of fun (x : A × Labels links side D) (y : B × Labels links side D) =>
        (u x.1 * ∏ e, P e (x.2 e) (y.2 e)) * v y.1) := by
  refine ⟨Matrix.of fun x z => u x.1 * ∏ e, P e (x.2 e) (z e),
    Matrix.of fun z y => if z = y.2 then v y.1 else 0, ?_⟩
  ext x y
  simp [Matrix.mul_apply]

omit [Fintype A] in
theorem rank_le_cut {C : Matrix A B ℂ} (h : BondState links side D C) :
    sharedDim C ≤ D ^ (crossing links side).card := by
  obtain ⟨L, R, rfl⟩ := h
  refine (rank_mul_le_left L R).trans ((rank_le_card_width L).trans ?_)
  simp [Labels]

variable [DecidableEq A] [DecidableEq B]

/-- Entanglement entropy in nats of any normalized bond factorization. -/
theorem entropy_le_cut {C : Matrix A B ℂ} (h : BondState links side D C)
    (hC : IsPureState C) :
    vonNeumannEntropy (reducedLeft C hC) ≤ (crossing links side).card * Real.log D := by
  refine (vonNeumannEntropy_reducedLeft_le_log_sharedDim C hC).trans ?_
  rw [← Real.log_pow, ← Nat.cast_pow]
  exact Real.log_le_log (Nat.cast_pos.mpr (one_le_sharedDim hC))
    (Nat.cast_le.mpr (rank_le_cut links side D h))

/-- Enumerate the product basis of crossing labels. -/
def labelIndex : Labels links side D ≃ Fin (D ^ (crossing links side).card) :=
  Fintype.equivFinOfCardEq (by simp [Labels])

/-- In the product basis the normalized diagonal state is exactly the
product of the individual normalized pair amplitudes. -/
theorem pair_amplitudes (x y : Labels links side D) :
    let n := D ^ (crossing links side).card
    maxEntangledMat n n n (labelIndex links side D x) (labelIndex links side D y) =
      ∏ e, if x e = y e then ((1 / Real.sqrt D : ℝ) : ℂ) else 0 := by
  dsimp only [maxEntangledMat, Matrix.of_apply]
  by_cases h : x = y
  · subst y
    have hs : Real.sqrt ((D : ℝ) ^ (crossing links side).card) =
        Real.sqrt D ^ (crossing links side).card := by
      rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt D ^ (crossing links side).card by positivity),
        ← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg D)]
    simp [hs, ← Complex.ofReal_pow]
  · have hne := (labelIndex links side D).injective.ne h
    obtain ⟨e, he⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)]
    simp [← Fin.ext_iff, hne]

/-- Maximally entangled pairs attain both bounds, including the empty cut. -/
theorem cut_sharp (hD : 0 < D) :
    let n := D ^ (crossing links side).card
    let C := maxEntangledMat n n n
    ∃ hC : IsPureState C, BondState links side D C ∧ sharedDim C = n ∧
      vonNeumannEntropy (reducedLeft C hC) = (crossing links side).card * Real.log D := by
  intro n C
  have hn : 1 ≤ n := pow_pos hD _
  have h := maxEntangledMat_sharedDim_and_entropy hn le_rfl le_rfl
  refine ⟨maxEntangledMat_isPureState hn le_rfl le_rfl, ?_, h.1, h.2.trans ?_⟩
  · let e := labelIndex links side D
    refine ⟨C.submatrix id e, (1 : Matrix (Fin n) (Fin n) ℂ).submatrix e id, ?_⟩
    ext i j
    rw [Matrix.mul_apply]
    change C i j = ∑ k, C i (e k) * (1 : Matrix (Fin n) (Fin n) ℂ) (e k) j
    rw [e.sum_comp (fun k => C i k * (1 : Matrix (Fin n) (Fin n) ℂ) k j)]
    simp [Matrix.one_apply]
  · rw [show n = _ from rfl, Nat.cast_pow, Real.log_pow]

end Cut

/-- Sites of a rectangular box with at least one layer on either side. -/
abbrev Site (w h l r : ℕ) := Fin w × Fin h × Fin (l + r + 2)

/-- Positive coordinate steps list every nearest-neighbour link once. -/
def cubicLinks (w h l r : ℕ) : Finset (Site w h l r × Site w h l r) :=
  Finset.univ.filter fun (p, q) =>
    (p.1.val + 1 = q.1.val ∧ p.2 = q.2) ∨
    (p.1 = q.1 ∧ p.2.1.val + 1 = q.2.1.val ∧ p.2.2 = q.2.2) ∨
    (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.val + 1 = q.2.2.val)

def lowerSide {w h l r : ℕ} (p : Site w h l r) : Bool := decide (p.2.2.val ≤ l)

/-- The cut between layers l and l+1 has one crossing per column,
independently of the extra depths l and r. -/
theorem planar_cut_count (w h l r : ℕ) :
    (crossing (cubicLinks w h l r) (lowerSide (l := l) (r := r))).card = w * h := by
  let edge (p : Fin w × Fin h) : Site w h l r × Site w h l r :=
    ((p.1, p.2, ⟨l, by omega⟩), (p.1, p.2, ⟨l + 1, by omega⟩))
  have he : crossing (cubicLinks w h l r) (lowerSide (l := l) (r := r)) =
      Finset.univ.image edge := by
    ext ⟨⟨x,y,z⟩,⟨u,v,t⟩⟩
    simp only [crossing, cubicLinks, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq, lowerSide, Finset.mem_image]
    constructor
    · rintro ⟨(⟨_, _, hz⟩ | ⟨_, _, hz⟩ | ⟨rfl, rfl, hz⟩), hn⟩
      · exact (hn (by rw [hz])).elim
      · exact (hn (by rw [hz])).elim
      · refine ⟨(x,y), ?_⟩
        simp only [edge, Prod.mk.injEq, true_and, Fin.ext_iff]
        by_cases h₁ : z.val ≤ l <;> by_cases h₂ : t.val ≤ l <;> simp [h₁, h₂] at hn <;> omega
    · rintro ⟨p, hp⟩
      change edge p = _ at hp
      have hm : edge p ∈ crossing (cubicLinks w h l r) (lowerSide (l := l) (r := r)) := by
        simp [edge, crossing, cubicLinks, lowerSide]
      rw [hp] at hm
      simpa [crossing, cubicLinks, lowerSide] using hm
  rw [he, Finset.card_image_of_injective _ (show Function.Injective edge from
    fun _ _ h => congrArg (fun e => (e.1.1, e.1.2.1)) h)]
  simp

/-- Reset N independent b-bit cells to the all-zero word. The heat is
chosen at the reversible limit permitted by the Second Law. -/
def cellErasure (bath : ThermalBath) (b N : ℕ) : Erasure bath where
  Ω := Fin N → Fin b → Bool
  proc := {
    initial := ProbDist.pi (fun _ : Fin N => ProbDist.uniformBits b)
    final := ProbDist.pointMass (fun _ _ => false)
    heat := bath.kT * (shannonEntropy (ProbDist.pi (fun _ : Fin N => ProbDist.uniformBits b)) -
      shannonEntropy (ProbDist.pointMass (fun (_ : Fin N) (_ : Fin b) => false)))
    second_law := second_law_of_heat_ge_entropy_drop _ _ le_rfl }

theorem cell_entropyDrop (bath : ThermalBath) (b N : ℕ) :
    (cellErasure bath b N).entropyDrop = (N : ℝ) * b * Real.log 2 := by
  change shannonEntropy (ProbDist.pi (fun _ : Fin N => ProbDist.uniformBits b)) -
    shannonEntropy (ProbDist.pointMass (fun (_ : Fin N) (_ : Fin b) => false)) = _
  rw [shannonEntropy_pointMass, sub_zero, shannonEntropy_pi]
  simp [shannonEntropy_uniformBits, mul_assoc]

/-- At dimension 2^b the entanglement of the maximally paired planar
cut equals the entropy removed by resetting one b-bit cell per column. -/
theorem planar_entropy_eq_drop (bath : ThermalBath) (b w h l r : ℕ) :
    let n := (2 ^ b) ^ (crossing (cubicLinks w h l r) (lowerSide (l := l) (r := r))).card
    let C := maxEntangledMat n n n
    ∃ hC : IsPureState C, vonNeumannEntropy (reducedLeft C hC) =
      (cellErasure bath b (w * h)).entropyDrop := by
  obtain ⟨hC, _, _, he⟩ := cut_sharp (cubicLinks w h l r)
    (lowerSide (l := l) (r := r)) (2 ^ b) (by positivity)
  refine ⟨hC, he.trans ?_⟩
  rw [planar_cut_count, cell_entropyDrop, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_assoc]

/-- The lower bound uses the process's Second Law field. -/
theorem cell_heat_ge (bath : ThermalBath) (b N : ℕ) :
    bath.kT * N * b * Real.log 2 ≤ (cellErasure bath b N).heat := by
  simpa only [cell_entropyDrop, mul_assoc] using (cellErasure bath b N).landauer

theorem cell_heat (bath : ThermalBath) (b N : ℕ) :
    (cellErasure bath b N).heat = bath.kT * (cellErasure bath b N).entropyDrop := rfl

variable {d : ℕ} (m : Measurer d) (b : ℕ) (N : (Fin d → ℝ) → ℕ)

def cells (k : Fin d → ℝ) := cellErasure m.bath b (N k)

theorem cells_noExcess : NoExcess m (cells m b N) := by
  intro k _
  unfold cells
  rw [cell_heat, bath_kT]

theorem area_quantum_newtonG :
    b * Real.log 2 / m.η = 4 * b * Real.log 2 * m.ħ * newtonG m.ħ m.η := by
  unfold newtonG
  field_simp [m.ħ_pos.ne', m.η_pos.ne']

/-- A negative change excludes records with nonnegative entropy drop under
the area law. A general Erasure may increase memory entropy. -/
theorem negative_area (rec : (Fin d → ℝ) → Erasure m.bath) (h : AreaLaw m rec)
    {k : Fin d → ℝ} (hk : IsNull k) (hneg : m.deltaA k < 0) :
    (rec k).entropyDrop < 0 := by
  rw [h k hk]
  exact mul_neg_of_pos_of_neg m.η_pos hneg

/-- A fixed cell area at the specified fan normalisations. Values of
`N` away from the fan are unrestricted. -/
def FanCounts (hd : 3 ≤ d) (a : ℝ) : Prop :=
  ∀ k ∈ fan hd, m.deltaA k = a * N k

/-- At the calibrated density, counting gives the entropy drop on the fan. -/
theorem fan_areaLaw (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) (hA : FanCounts m N hd a)
    (hη : m.η = b * Real.log 2 / a) :
    ∀ k ∈ fan hd, (cells m b N k).entropyDrop = m.η * m.deltaA k := by
  intro k hk
  unfold cells
  rw [cell_entropyDrop, hA k hk, hη, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
  ring

/-- Counting derives the entropy side only and the heat side is still assumed.
For reversible cells, identifying the heat on the fan is equivalent to
ledger balance on the entire null cone. -/
theorem fan_ledger (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) (hA : FanCounts m N hd a)
    (hη : m.η = b * Real.log 2 / a) :
    (∀ k ∈ fan hd, m.deltaQ k = (cells m b N k).heat) ↔ LedgerBalances m := by
  have price (k) (hk : k ∈ fan hd) :
      (cells m b N k).heat = m.temperature * m.η * m.deltaA k := by
    rw [mul_assoc, ← fan_areaLaw m b N hd ha hA hη k hk]
    unfold cells
    rw [cell_heat, bath_kT]
  constructor
  · intro h
    apply ledgerBalances_of_fan hd
    intro k hk
    have hmem := (mem_fan hd k).mpr hk
    exact (h k hmem).trans (price k hmem)
  · intro h k hk
    exact (h k (inFan_isNull hd ((mem_fan hd k).mp hk))).trans (price k hk).symm

/-- On the fan, any area law with entropy drops in units of b bits
quantises area in units of b log 2 / η, also expressed using G_N. -/
theorem fan_area_quantum (hd : 3 ≤ d) (rec : (Fin d → ℝ) → Erasure m.bath)
    (h : ∀ k ∈ fan hd, (rec k).entropyDrop = m.η * m.deltaA k)
    (hc : ∀ k ∈ fan hd, ∃ n : ℕ, (rec k).entropyDrop = n * (b * Real.log 2)) :
    ∀ k ∈ fan hd, ∃ n : ℕ, m.deltaA k = n * (b * Real.log 2 / m.η) ∧
      m.deltaA k = n * (4 * b * Real.log 2 * m.ħ * newtonG m.ħ m.η) := by
  intro k hk
  obtain ⟨n, hn⟩ := hc k hk
  have eq : m.deltaA k = n * (b * Real.log 2 / m.η) := by
    rw [← mul_div_assoc, eq_div_iff m.η_pos.ne', mul_comm, ← h k hk, hn]
  exact ⟨n, eq, by rw [← area_quantum_newtonG, eq]⟩

/-- Rescaling a null generator multiplies area by the square of the scale.
The origin is excluded because the area equation only holds on nonzero vectors. -/
theorem null_area_smul {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ} (ht : t ≠ 0) :
    IsNull (t • k) ∧ m.deltaA (t • k) = t ^ 2 * m.deltaA k := by
  have scale (R : Matrix (Fin d) (Fin d) ℝ) :
      (t • k) ⬝ᵥ (R *ᵥ (t • k)) = t ^ 2 * (k ⬝ᵥ (R *ᵥ k)) := by
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have htk : IsNull (t • k) := by
    refine ⟨?_, smul_ne_zero ht hk.2⟩
    unfold minkowskiForm
    rw [scale, show k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 from hk.1, mul_zero]
  refine ⟨htk, ?_⟩
  rw [m.raychaudhuri_area _ htk, m.raychaudhuri_area _ hk, scale, mul_left_comm]

/-- The count belongs to the fan normalisation. Along its punctured ray
the area is scaled by t², with no count required at the rescaled vector. -/
theorem fan_area_smul {hd : 3 ≤ d} {a : ℝ} (hA : FanCounts m N hd a)
    {k : Fin d → ℝ} (hk : k ∈ fan hd) {t : ℝ} (ht : t ≠ 0) :
    m.deltaA (t • k) = t ^ 2 * (a * N k) := by
  rw [(null_area_smul m (inFan_isNull hd ((mem_fan hd k).mp hk)) ht).2, hA k hk]

/-- A quadratic area cannot take nonzero values in a fixed discrete
lattice on the entire null cone. Rescaling by 1/(N+1) would give a
strictly fractional count. -/
theorem counts_vanish {a : ℝ} (ha : 0 < a)
    (hA : ∀ k, IsNull k → m.deltaA k = a * N k) (k : Fin d → ℝ) (hk : IsNull k) :
    N k = 0 := by
  let t : ℝ := ((N k : ℝ) + 1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨htk, scale⟩ := null_area_smul m hk ht.ne'
  have eq : (N (t • k) : ℝ) = t ^ 2 * N k := by
    apply mul_left_cancel₀ ha.ne'
    rw [← hA _ htk, mul_left_comm a, ← hA _ hk, scale]
  have small : (N (t • k) : ℝ) < 1 := by
    rw [eq]
    change ((N k : ℝ) + 1)⁻¹ ^ 2 * N k < 1
    rw [inv_pow, inv_mul_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) (N k)]
  have zero : N (t • k) = 0 := Nat.lt_one_iff.mp (by exact_mod_cast small)
  rw [zero, Nat.cast_zero] at eq
  exact_mod_cast (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ ht.ne')

/-- Calibrated fan counts and fan heat identification at each point give
the field equation with G_N = 1 / (4 ħ η). -/
theorem einstein_of_fan_cells {M : Type*} {s : Geometry.Region M d} (hd : 3 ≤ d)
    (ms : MeasurerField s) {a : ℝ} (counts : M → (Fin d → ℝ) → ℕ)
    (ha : 0 < a) (hA : ∀ x, FanCounts (ms.measurer x) (counts x) hd a)
    (hη : ms.η = b * Real.log 2 / a)
    (hQ : ∀ x, ∀ k ∈ fan hd,
      (ms.measurer x).deltaQ k = (cells (ms.measurer x) b (counts x) k).heat) :
    ∃ Λ : ℝ, ∀ x : M,
      s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d =
        (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x :=
  (einstein_iff_canonical_landauer_ledgers_balance hd s ms).mp fun x =>
    (canonical_registrationLedger_iff ms x).mpr
      ((fan_ledger _ b _ hd ha (hA x) hη).mp (hQ x))

/-- Unit pencil, identity curvature and stress equal to the identity
times the reversible price of one bit. The temperature is unchanged
from `stressedMeasurer` since ℓ, c and ħ are still one. -/
def unitCellMeasurer : Measurer 3 :=
  quadraticMeasurer 3 1 1 1 (Real.log 2) 1 zero_lt_one zero_lt_one zero_lt_one
    (Real.log_pos one_lt_two) zero_lt_one
    ((stressedMeasurer.temperature * Real.log 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    1 (Matrix.isSymm_one.smul _) Matrix.isSymm_one

/-- The squared Euclidean lengths on the fan are 2 and 5² + 3² + 4². -/
def unitCellCount (k : Fin 3 → ℝ) : ℕ := if k 0 = 5 then 50 else 2

/-- With unit cell area and one bit per cell, the axis generators
erase two cells each and the Pythagorean generators fifty each.
The heat identification and the full ledger hold simultaneously. -/
theorem nonzero_fan_cells :
    FanCounts unitCellMeasurer unitCellCount (le_refl 3) 1 ∧
    unitCellMeasurer.η = (1 : ℕ) * Real.log 2 / 1 ∧
    (∀ k ∈ fan (le_refl 3),
      unitCellMeasurer.deltaQ k = (cells unitCellMeasurer 1 unitCellCount k).heat) ∧
    LedgerBalances unitCellMeasurer ∧
    ∃ k ∈ fan (le_refl 3), unitCellCount k ≠ 0 := by
  have hA : FanCounts unitCellMeasurer unitCellCount (le_refl 3) 1 := by
    intro k hk
    change 1 * (k ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ k)) = _
    rcases (mem_fan _ k).mp hk with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, j, hi, hj, hij⟩
    · have hi' : i ≠ 0 := fun e => hi (congrArg Fin.val e)
      rw [symm_quad_two Matrix.isSymm_one]
      norm_num [unitCellCount, Matrix.one_apply, basisVec, Pi.single_apply, hi', Ne.symm hi']
    · have hi' : i ≠ 0 := fun e => hi (congrArg Fin.val e)
      rw [symm_quad_two Matrix.isSymm_one]
      norm_num [unitCellCount, Matrix.one_apply, basisVec, Pi.single_apply, hi', Ne.symm hi']
    · have hi' : i ≠ 0 := fun e => hi (congrArg Fin.val e)
      have hj' : j ≠ 0 := fun e => hj (congrArg Fin.val e)
      rw [symm_quad_three Matrix.isSymm_one]
      norm_num [unitCellCount, Matrix.one_apply, basisVec, Pi.single_apply, hi', hj',
        Ne.symm hi', Ne.symm hj', hij]
  have hη : unitCellMeasurer.η = (1 : ℕ) * Real.log 2 / 1 := by
    rw [Nat.cast_one, one_mul, div_one]
    rfl
  have bal : LedgerBalances unitCellMeasurer := by
    intro k _
    change (1 / 1 * 1 : ℝ) * (k ⬝ᵥ (((stressedMeasurer.temperature * Real.log 2) •
      (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ k)) =
      stressedMeasurer.temperature * Real.log 2 * (1 * (k ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ k)))
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, div_one, one_mul, one_mul, one_mul]
  refine ⟨hA, hη, (fan_ledger _ 1 _ _ zero_lt_one hA hη).mpr bal, bal,
    _, (mem_fan _ _).mpr (InFan.plus (1 : Fin 3) (by decide)), ?_⟩
  unfold unitCellCount
  split <;> decide

/-- The cut bound, its sharpness, planar count, fan area law and converse
quantization on the fan. The last two implications have separate hypotheses. -/
theorem area_from_cut {V A B : Type} [DecidableEq V] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (links : Finset (V × V)) (side : V → Bool)
    (D : ℕ) (hD : 0 < D) :
    (∀ C : Matrix A B ℂ, BondState links side D C → ∀ hC : IsPureState C,
      vonNeumannEntropy (reducedLeft C hC) ≤ (crossing links side).card * Real.log D) ∧
    (let n := D ^ (crossing links side).card
     let C := maxEntangledMat n n n
     ∃ hC : IsPureState C, BondState links side D C ∧ sharedDim C = n ∧
       vonNeumannEntropy (reducedLeft C hC) = (crossing links side).card * Real.log D) ∧
    (∀ w h l r, (crossing (cubicLinks w h l r) (lowerSide (l := l) (r := r))).card = w * h) ∧
    (∀ (hd : 3 ≤ d) (a : ℝ), 0 < a → FanCounts m N hd a →
      m.η = b * Real.log 2 / a →
      ∀ k ∈ fan hd, (cells m b N k).entropyDrop = m.η * m.deltaA k) ∧
    (∀ (hd : 3 ≤ d) (rec : (Fin d → ℝ) → Erasure m.bath),
      (∀ k ∈ fan hd, (rec k).entropyDrop = m.η * m.deltaA k) →
      (∀ k ∈ fan hd, ∃ n : ℕ, (rec k).entropyDrop = n * (b * Real.log 2)) →
      ∀ k ∈ fan hd, ∃ n : ℕ, m.deltaA k = n * (b * Real.log 2 / m.η) ∧
        m.deltaA k = n * (4 * b * Real.log 2 * m.ħ * newtonG m.ħ m.η)) :=
  ⟨fun _ => entropy_le_cut links side D, cut_sharp links side D hD, planar_cut_count,
    fun hd _ => fan_areaLaw m b N hd, fan_area_quantum m b⟩

end

end Unification.AreaFromCut

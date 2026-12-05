import Unification.PathProductGeometry
import Unification.PulseDynamics
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Dynamics and observability of actual path products

Weighting each shared-index slice preserves realizability. The one-record
collision relation is forward invariant exactly when all weights agree. If
the weights are distinct, a finite record history recovers the path tensor.
On the full-inner-rank locus, just two records suffice, using the rank-one
slice constraint rather than treating the entries as independent.

These are discrete algebraic results over a field, with known fixed weights
and exact records. No physical scaling or computational exponent is assumed.

Scope: the two-record theorem describes the low-dimensional corner. It needs full
inner rank, so the hidden width `n` is at most the record's `min m p`. When
`n ≥ min m p` the attainable records are every matrix
(`PathProductGeometry.realizedContract_surjective_iff`), so rank alone excludes
no possible record; each chosen record still restricts the hidden tensor to
its contraction fibre. The `n`-record bound is an exact Vandermonde argument.
`PathObservationHorizon` proves it sharp over the entire realizable carrier,
including hidden widths above the record width. `PathPrecision` proves that
no positive observation-separation bound is uniform over arbitrarily clustered
distinct rates, even over a prescribed finite horizon. Recovery for unknown
rates or specified finite precision requires additional hypotheses and bounds.
-/

namespace Unification.PathProductDynamics

open PulseCycle PathProductGeometry
open scoped BigOperators

variable {K : Type*} [Field K] {m n p : ℕ}

/-- Each shared-index slice has its own scalar evolution factor. -/
def weightedStep (w : Fin n → K) (T : PathTensor K m n p) : PathTensor K m n p :=
  fun i j k => w j * T i j k

theorem weightedStep_pathProducts (w : Fin n → K)
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) :
    weightedStep w (pathProducts A B) =
      pathProducts (fun i j => w j * A i j) B := by
  funext i j k
  simp only [weightedStep, pathProducts, mul_assoc]

theorem weightedStep_isRealizable (w : Fin n → K) {T : PathTensor K m n p}
    (h : IsRealizable T) : IsRealizable (weightedStep w T) := by
  obtain ⟨A, B, rfl⟩ := h
  rw [weightedStep_pathProducts]
  exact pathProducts_isRealizable _ _

/-- An actual endomorphism of the constrained state carrier. -/
def realizedStep (w : Fin n → K) (T : RealizableTensor K m n p) :
    RealizableTensor K m n p :=
  ⟨weightedStep w T.val, weightedStep_isRealizable w T.property⟩

theorem contract_weightedStep_pathProducts (w : Fin n → K)
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) :
    contract (weightedStep w (pathProducts A B)) = A * Matrix.diagonal w * B := by
  ext i k
  change (∑ j, w j * (A i j * B j k)) = ((A * Matrix.diagonal w) * B) i k
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem contract_weightedStep_cancellation (w : Fin n → K) (a b : Fin n) :
    contract (weightedStep w (cancellationTensor (K := K) (m := m) (p := p) a b)) =
      Matrix.of (fun _ _ => w a - w b) := by
  ext i k
  simp [contract, weightedStep, cancellationTensor, pathProducts, mul_sub,
    mul_ite, Finset.sum_sub_distrib]

/-- One-record equality is preserved by the hidden evolution, on actual tensors. -/
def ReadoutClosed (w : Fin n → K) : Prop :=
  ∀ (T U : PathTensor K m n p), IsRealizable T → IsRealizable U →
    contract T = contract U → contract (weightedStep w T) = contract (weightedStep w U)

/-- Exact closure criterion, including the empty and singleton inner index.
Nonempty outer indices are needed to detect unequal weights. -/
theorem readoutClosed_iff (hm : 0 < m) (hp : 0 < p) (w : Fin n → K) :
    ReadoutClosed (m := m) (p := p) w ↔ ∀ a b, w a = w b := by
  constructor
  · intro h a b
    have he := h (cancellationTensor a b) 0 (cancellationTensor_isRealizable a b)
      zero_isRealizable (by rw [contract_cancellationTensor, map_zero])
    rw [contract_weightedStep_cancellation] at he
    have hv := congrArg (fun M : Matrix (Fin m) (Fin p) K => M ⟨0, hm⟩ ⟨0, hp⟩) he
    have hz : w a - w b = 0 := by simpa [contract, weightedStep] using hv
    exact sub_eq_zero.mp hz
  · intro hw T U _ _ hTU
    cases n with
    | zero =>
      ext i k
      simp [contract]
    | succ n =>
      have hstep (V : PathTensor K m (n + 1) p) : weightedStep w V = w 0 • V := by
        funext i j k
        simp [weightedStep, hw j 0]
      rw [hstep, hstep, map_smul, map_smul, hTU]

/-- The closure criterion stated directly for the constrained pulse's code. -/
theorem realized_code_forwardInvariant_iff (hm : 0 < m) (hp : 0 < p)
    (w : Fin n → K) :
    PulseDynamics.ForwardInvariant
      (realizedPulse (K := K) (m := m) (n := n) (p := p)).code (realizedStep w) ↔
      ∀ a b, w a = w b := by
  rw [← readoutClosed_iff hm hp w]
  constructor
  · intro h T U hT hU he
    exact h (x := ⟨T, hT⟩) (y := ⟨U, hU⟩) he
  · intro h T U he
    exact h T.val U.val T.property U.property he

/-- Observation at nonnegative integer time. Time zero is the unweighted sum. -/
def momentRecord (w : Fin n → K) (t : ℕ) (T : PathTensor K m n p) :
    Matrix (Fin m) (Fin p) K :=
  Matrix.of fun i k => ∑ j, w j ^ t * T i j k

@[simp] theorem momentRecord_zero (w : Fin n → K) (T : PathTensor K m n p) :
    momentRecord w 0 T = contract T := by
  ext i k
  simp [momentRecord, contract]

@[simp] theorem momentRecord_one (w : Fin n → K) (T : PathTensor K m n p) :
    momentRecord w 1 T = contract (weightedStep w T) := by
  ext i k
  simp [momentRecord, contract, weightedStep]

theorem momentRecord_succ (w : Fin n → K) (t : ℕ) (T : PathTensor K m n p) :
    momentRecord w (t + 1) T = momentRecord w t (weightedStep w T) := by
  ext i k
  simp [momentRecord, weightedStep, pow_succ, mul_assoc]

/-- The moment formula is exactly the observation history of the constrained
state evolution, rather than an independently defined family of measurements. -/
theorem realized_history_eq_momentRecord (w : Fin n → K)
    (T : RealizableTensor K m n p) (t : ℕ) :
    PulseDynamics.history (realizedStep w) realizedContract T t =
      momentRecord w t T.val := by
  induction t generalizing T with
  | zero =>
    simp [PulseDynamics.history, PulseDynamics.orbit, realizedContract]
  | succ t ih =>
    have hshift := congrFun (PulseDynamics.history_step
      (realizedStep w) realizedContract T) t
    calc
      PulseDynamics.history (realizedStep w) realizedContract T (t + 1) =
          PulseDynamics.history (realizedStep w) realizedContract (realizedStep w T) t :=
        hshift.symm
      _ = momentRecord w t (weightedStep w T.val) := ih (realizedStep w T)
      _ = momentRecord w (t + 1) T.val := (momentRecord_succ w t T.val).symm

/-- Distinct known weights make the first `n` records injective, even on the
ambient tensor space. This is a sufficient observation bound, not a necessity
claim for the smaller realizable carrier. -/
theorem first_n_records_injective (w : Fin n → K) (hw : Function.Injective w) :
    Function.Injective (fun T : PathTensor K m n p =>
      fun t : Fin n => momentRecord w t.val T) := by
  intro T U h
  funext i j k
  have hz : (fun l : Fin n => T i l k - U i l k) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hw
    intro t
    have he := congrArg (fun f : Fin n → Matrix (Fin m) (Fin p) K => f t i k) h
    change (∑ l, w l ^ t.val * T i l k) = ∑ l, w l ^ t.val * U i l k at he
    simp only [sub_mul, Finset.sum_sub_distrib]
    simpa only [mul_comm] using sub_eq_zero.mpr he
  have he := congrFun hz j
  exact sub_eq_zero.mp he

/-- Distinct weights make the entire realizable system observable, without a
full-rank assumption and even when one of the weights is zero. -/
theorem realized_history_injective (w : Fin n → K) (hw : Function.Injective w) :
    Function.Injective (PulseDynamics.history (realizedStep w)
      (realizedContract (K := K) (m := m) (n := n) (p := p))) := by
  intro T U h
  apply Subtype.ext
  apply first_n_records_injective w hw
  funext t
  change momentRecord w t.val T.val = momentRecord w t.val U.val
  rw [← realized_history_eq_momentRecord w T t.val,
    ← realized_history_eq_momentRecord w U t.val]
  exact congrFun h t.val

/-- A matrix commuting with a diagonal matrix with distinct entries is diagonal. -/
theorem diagonal_of_commute (w : Fin n → K) (hw : Function.Injective w)
    (G : Matrix (Fin n) (Fin n) K)
    (hG : Matrix.diagonal w * G = G * Matrix.diagonal w) :
    G = Matrix.diagonal (fun j => G j j) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · have he := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) hG
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    have hz : (w i - w j) * G i j = 0 := by
      calc
        (w i - w j) * G i j = w i * G i j - G i j * w j := by ring
        _ = 0 := sub_eq_zero.mpr he
    have hg : G i j = 0 := (mul_eq_zero.mp hz).resolve_left
      (sub_ne_zero.mpr (fun h => hij (hw h)))
    simpa [Matrix.diagonal_apply, hij] using hg

/-- Two records determine the actual slices when the first left factor has a
left inverse and the second right factor has a right inverse. These are the
exact cancellation hypotheses used by the proof. -/
theorem two_records_determine_pathProducts_of_inverses
    (w : Fin n → K) (hw : Function.Injective w)
    (A C : Matrix (Fin m) (Fin n) K) (B D : Matrix (Fin n) (Fin p) K)
    (L : Matrix (Fin n) (Fin m) K) (R : Matrix (Fin p) (Fin n) K)
    (hL : L * A = 1) (hR : D * R = 1)
    (hzero : A * B = C * D)
    (hone : A * Matrix.diagonal w * B = C * Matrix.diagonal w * D) :
    pathProducts A B = pathProducts C D := by
  let G : Matrix (Fin n) (Fin n) K := B * R
  have hC : A * G = C := by
    dsimp [G]
    rw [← Matrix.mul_assoc, hzero, Matrix.mul_assoc, hR, Matrix.mul_one]
  have hB : B = G * D := by
    have he := congrArg (fun M : Matrix (Fin m) (Fin p) K => L * M) hzero
    rw [← hC] at he
    simpa only [← Matrix.mul_assoc, hL, Matrix.one_mul] using he
  have hcomm : Matrix.diagonal w * G = G * Matrix.diagonal w := by
    have he := congrArg (fun M : Matrix (Fin m) (Fin p) K => L * M * R) hone
    have he' : (L * A) * Matrix.diagonal w * (B * R) =
        (L * C) * Matrix.diagonal w * (D * R) := by
      simpa only [Matrix.mul_assoc] using he
    have hLC : L * C = G := by
      rw [← hC, ← Matrix.mul_assoc, hL, Matrix.one_mul]
    simpa only [hL, hR, hLC, Matrix.one_mul, Matrix.mul_one] using he'
  have hdiag := diagonal_of_commute w hw G hcomm
  have hAv (i : Fin m) (j : Fin n) : C i j = A i j * G j j := by
    calc
      C i j = (A * G) i j := by rw [hC]
      _ = (A * Matrix.diagonal (fun l => G l l)) i j :=
        congrArg (fun H : Matrix (Fin n) (Fin n) K => (A * H) i j) hdiag
      _ = A i j * G j j := Matrix.mul_diagonal _ _ _ _
  have hBv (j : Fin n) (k : Fin p) : B j k = G j j * D j k := by
    calc
      B j k = (G * D) j k := by rw [hB]
      _ = (Matrix.diagonal (fun l => G l l) * D) j k :=
        congrArg (fun H : Matrix (Fin n) (Fin n) K => (H * D) j k) hdiag
      _ = G j j * D j k := Matrix.diagonal_mul _ _ _ _
  funext i j k
  simp only [pathProducts, hAv, hBv, mul_assoc]

/-- On the full-inner-rank locus, one unweighted and one weighted record
uniquely determine every ordered slice. This is stronger than the ambient
Vandermonde bound because it uses realizability. -/
theorem two_records_determine_pathProducts
    (w : Fin n → K) (hw : Function.Injective w)
    (A C : Matrix (Fin m) (Fin n) K) (B D : Matrix (Fin n) (Fin p) K)
    (hrank : (A * B).rank = n)
    (hzero : A * B = C * D)
    (hone : A * Matrix.diagonal w * B = C * Matrix.diagonal w * D) :
    pathProducts A B = pathProducts C D := by
  have hA : A.rank = n := le_antisymm A.rank_le_width
    (hrank.ge.trans (Matrix.rank_mul_le_left A B))
  have hrCD : (C * D).rank = n := by rw [← hzero]; exact hrank
  have hD : D.rank = n := le_antisymm D.rank_le_height
    (hrCD.ge.trans (Matrix.rank_mul_le_right C D))
  obtain ⟨L, hL⟩ := (Matrix.vecMul_surjective_iff_exists_left_inverse (A := A)).mp
    ((Matrix.vecMul_surjective_iff_rank_eq_card (M := A)).mpr (by simpa using hA))
  obtain ⟨R, hR⟩ := (Matrix.mulVec_surjective_iff_exists_right_inverse (A := D)).mp
    ((Matrix.mulVec_surjective_iff_rank_eq_card (M := D)).mpr (by simpa using hD))
  exact two_records_determine_pathProducts_of_inverses w hw A C B D L R hL hR hzero hone

/-- The two-record result on the nonlinear tensor carrier itself. -/
theorem two_records_determine_realizable
    (w : Fin n → K) (hw : Function.Injective w)
    {T U : PathTensor K m n p} (hT : IsRealizable T) (hU : IsRealizable U)
    (hrank : (contract T).rank = n)
    (hzero : contract T = contract U)
    (hone : contract (weightedStep w T) = contract (weightedStep w U)) : T = U := by
  obtain ⟨A, B, rfl⟩ := hT
  obtain ⟨C, D, rfl⟩ := hU
  rw [contract_pathProducts] at hrank
  simp only [contract_pathProducts] at hzero
  simp only [contract_weightedStep_pathProducts] at hone
  exact two_records_determine_pathProducts w hw A C B D hrank hzero hone

#print axioms weightedStep_isRealizable
#print axioms readoutClosed_iff
#print axioms realized_code_forwardInvariant_iff
#print axioms realized_history_eq_momentRecord
#print axioms first_n_records_injective
#print axioms realized_history_injective
#print axioms two_records_determine_pathProducts_of_inverses
#print axioms two_records_determine_pathProducts
#print axioms two_records_determine_realizable

end Unification.PathProductDynamics

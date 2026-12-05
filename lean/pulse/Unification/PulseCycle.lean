import Mathlib.LinearAlgebra.Dimension.Constructions
import Unification.DimensionalPulse
import Unification.GraphConsensus
import Unification.TwoOscillatorLock

/-!
# The three beats of a pulse

Multiply forms the path products, compress sums over the shared index, and resync reads
the compressed record together with its neighbourhood. The contraction results concern
finite-dimensional linear algebra. The paper's nine-fourths efficiency hypothesis is
outside their scope.

For the continuous graph model, see `GraphConsensus.mean_conserved`,
`GraphConsensus.energy_derivative`, and `GraphConsensus.tends_to_mean`. The discrete
step below averages real phase representatives. For the two-clock threshold and drift
outside it, see `TwoOscillatorLock.adler_fixed_point_zero_coupling`,
`TwoOscillatorLock.adler_fixed_point_iff`, and `TwoOscillatorLock.adler_no_lock_drift`.
-/

namespace Unification.DimensionalPulse

namespace Pulse

variable {X Y R X' Y' R' : Type*}

/-- Transport the lift, evolution, and collapse along equivalences of their carriers. -/
def reindex (p : Pulse X Y R) (eX : X ≃ X') (eY : Y ≃ Y') (eR : R ≃ R') :
    Pulse X' Y' R' where
  lift := eY ∘ p.lift ∘ eX.symm
  lift_injective := eY.injective.comp (p.lift_injective.comp eX.symm.injective)
  evolve := eY ∘ p.evolve ∘ eY.symm
  collapse := eR ∘ p.collapse ∘ eY.symm

@[simp] theorem record_reindex (p : Pulse X Y R) (eX : X ≃ X') (eY : Y ≃ Y')
    (eR : R ≃ R') (x : X) : (p.reindex eX eY eR).record (eX x) = eR (p.record x) := by
  simp [record, evolved, reindex]

/-- Change of coordinates preserves and reflects every collision. -/
theorem code_reindex_iff (p : Pulse X Y R) (eX : X ≃ X') (eY : Y ≃ Y') (eR : R ≃ R')
    (x y : X) : (p.reindex eX eY eR).code (eX x) (eX y) ↔ p.code x y := by
  simp only [code_iff, record_reindex, eR.injective.eq_iff]

/-- Adimensional shape is the record collision partition, compared up to an equivalence
of state carriers preserving the relation in both directions. The shape invariance depends
only on relations and holds at every absolute size. -/
def SameShape (p : Pulse X Y R) (q : Pulse X' Y' R') : Prop :=
  ∃ e : X ≃ X', ∀ x y, p.code x y ↔ q.code (e x) (e y)

theorem sameShape_reindex (p : Pulse X Y R) (eX : X ≃ X') (eY : Y ≃ Y') (eR : R ≃ R') :
    p.SameShape (p.reindex eX eY eR) :=
  ⟨eX, fun x y => (p.code_reindex_iff eX eY eR x y).symm⟩

/-- An ordered collision pair consists of two distinct states with the same record. -/
def CollisionPairs (p : Pulse X Y R) :=
  {xy : X × X // xy.1 ≠ xy.2 ∧ p.code xy.1 xy.2}

/-- Reindexing gives a bijection on ordered collision pairs. -/
def collisionPairs_reindex (p : Pulse X Y R) (eX : X ≃ X') (eY : Y ≃ Y')
    (eR : R ≃ R') : p.CollisionPairs ≃ (p.reindex eX eY eR).CollisionPairs :=
  Equiv.subtypeEquiv (eX.prodCongr eX) fun xy =>
    and_congr (not_congr eX.injective.eq_iff).symm
      (p.code_reindex_iff eX eY eR xy.1 xy.2).symm

theorem collision_count_reindex (p : Pulse X Y R) (eX : X ≃ X') (eY : Y ≃ Y')
    (eR : R ≃ R') :
    Nat.card (p.reindex eX eY eR).CollisionPairs = Nat.card p.CollisionPairs :=
  Nat.card_congr (p.collisionPairs_reindex eX eY eR).symm

/-- The quotient carriers are equivalent even when the code is infinite. -/
def codeEquiv_reindex (p : Pulse X Y R) (eX : X ≃ X') (eY : Y ≃ Y')
    (eR : R ≃ R') : Quotient p.code ≃ Quotient (p.reindex eX eY eR).code :=
  Quotient.congr eX fun x y => (p.code_reindex_iff eX eY eR x y).symm

theorem code_card_reindex (p : Pulse X Y R) (eX : X ≃ X') (eY : Y ≃ Y')
    (eR : R ≃ R') : Nat.card (Quotient (p.reindex eX eY eR).code) =
      Nat.card (Quotient p.code) :=
  Nat.card_congr (p.codeEquiv_reindex eX eY eR).symm

end Pulse

namespace LinearPulse

variable {K X Y R : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup R] [Module K R]

/-- Change the scale of the lift while keeping it injective. -/
def scaleLift (p : LinearPulse K X Y R) (a : K) (ha : a ≠ 0) : LinearPulse K X Y R :=
  { p with
    lift := a • p.lift
    lift_injective := (smul_right_injective Y ha).comp p.lift_injective }

/-- Change the scale of the readout. -/
def scaleRecord (p : LinearPulse K X Y R) (a : K) : LinearPulse K X Y R :=
  { p with collapse := a • p.collapse }

theorem ker_scaleLift (p : LinearPulse K X Y R) (a : K) (ha : a ≠ 0) :
    LinearMap.ker (p.scaleLift a ha).record = LinearMap.ker p.record := by
  ext x
  simp [LinearMap.mem_ker, record, evolved, scaleLift, ha]

theorem ker_scaleRecord (p : LinearPulse K X Y R) (a : K) (ha : a ≠ 0) :
    LinearMap.ker (p.scaleRecord a).record = LinearMap.ker p.record := by
  ext x
  simp [LinearMap.mem_ker, record, evolved, scaleRecord, ha]

end LinearPulse

end Unification.DimensionalPulse

namespace Unification.PulseCycle

open DimensionalPulse
open scoped BigOperators

section Contraction

variable {K : Type*} [Field K] {m n p : ℕ}

/-- The lifted space of independently variable path entries. -/
abbrev PathTensor (K : Type*) (m n p : ℕ) := Fin m → Fin n → Fin p → K

/-- Multiply entries along each two-link path before summing. -/
def pathProducts (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) :
    PathTensor K m n p := fun i j k => A i j * B j k

/-- Compress the lifted tensor by summing the shared index. -/
def contract : PathTensor K m n p →ₗ[K] Matrix (Fin m) (Fin p) K where
  toFun T := Matrix.of fun i k => ∑ j, T i j k
  map_add' T U := by
    ext i k
    change (∑ j, (T i j k + U i j k)) = (∑ j, T i j k) + ∑ j, U i j k
    exact Finset.sum_add_distrib
  map_smul' a T := by
    ext i k
    change ∑ j, a * T i j k = a * ∑ j, T i j k
    exact (Finset.mul_sum ..).symm

theorem matrix_mul_entry (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K)
    (i : Fin m) (k : Fin p) : (A * B) i k = ∑ j, A i j * B j k :=
  Matrix.mul_apply

theorem contract_pathProducts (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin n) (Fin p) K) : contract (pathProducts A B) = A * B := by
  ext i k
  exact (matrix_mul_entry A B i k).symm

/-- A zero right factor makes the all-one and all-zero left factors collide.
The argument only needs the left matrix to have an entry. -/
theorem matrix_product_not_injective (hm : 0 < m) (hn : 0 < n) :
    ¬ Function.Injective fun AB : Matrix (Fin m) (Fin n) K × Matrix (Fin n) (Fin p) K =>
      AB.1 * AB.2 := by
  intro h
  have hAB := h (a₁ := (Matrix.of fun _ _ => 1, 0)) (a₂ := (0, 0)) (by simp)
  have hA := congrArg (fun AB => AB.1 ⟨0, hm⟩ ⟨0, hn⟩) hAB
  exact one_ne_zero hA

/-- A single shared-index slice suffices to encode any target matrix. -/
theorem contract_surjective (hn : 0 < n) :
    Function.Surjective (contract (K := K) (m := m) (n := n) (p := p)) := by
  let j₀ : Fin n := ⟨0, hn⟩
  intro M
  refine ⟨fun i j k => if j = j₀ then M i k else 0, ?_⟩
  ext i k
  change (∑ j : Fin n, if j = j₀ then M i k else 0) = M i k
  simp

theorem pathTensor_finrank : Module.finrank K (PathTensor K m n p) = m * n * p := by
  simp [PathTensor, Module.finrank_pi_fintype, Nat.mul_assoc]

theorem contract_ker_finrank (hn : 0 < n) :
    Module.finrank K (LinearMap.ker (contract (K := K) (m := m) (n := n) (p := p))) =
      m * p * (n - 1) := by
  have h := (contract (K := K) (m := m) (n := n) (p := p)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (contract_surjective hn), finrank_top, Module.finrank_matrix,
    Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one, pathTensor_finrank] at h
  have hd : m * n * p = m * p + m * p * (n - 1) := by
    have hsplit : n = 1 + (n - 1) := by omega
    calc
      m * n * p = (m * p) * n := by ac_rfl
      _ = (m * p) * (1 + (n - 1)) := congrArg ((m * p) * ·) hsplit
      _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Contraction as a linear pulse on the full path-tensor space. -/
def contractionPulse : LinearPulse K (PathTensor K m n p) (PathTensor K m n p)
    (Matrix (Fin m) (Fin p) K) where
  lift := LinearMap.id
  lift_injective := Function.injective_id
  evolve := LinearMap.id
  collapse := contract

theorem contraction_code_iff (T U : PathTensor K m n p) :
    contractionPulse.toPulse.code T U ↔ T - U ∈ LinearMap.ker contract :=
  contractionPulse.code_iff_sub_mem_ker

/-- The linear code is the quotient by the zero-sum path differences. -/
noncomputable def contraction_linear_code (hn : 0 < n) :
    (PathTensor K m n p ⧸ LinearMap.ker (contract (K := K) (m := m) (n := n) (p := p))) ≃ₗ[K]
      Matrix (Fin m) (Fin p) K :=
  (contractionPulse (K := K)).code_of_collapse.trans
    (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr (contract_surjective hn)))

/-- With a nonempty shared index, all matrices occur as records of path tensors. -/
noncomputable def contraction_code (hn : 0 < n) :
    Quotient (contractionPulse (K := K) (m := m) (n := n) (p := p)).toPulse.code ≃
      Matrix (Fin m) (Fin p) K :=
  contractionPulse.toPulse.code_of_surjective_collapse (contract_surjective hn)

end Contraction

section Resync

variable {V G : Type*} [AddCommGroup G]

/-- Shift the zero of phase independently at each vertex. -/
def gaugeShift (θ : V → V → G) (s : V → G) (i j : V) : G := θ i j + s i - s j

/-- Sum the links from `start` through the listed sites and on to `finish`. -/
def routeSum (θ : V → V → G) (finish : V) (start : V) : List V → G
  | [] => θ start finish
  | next :: rest => θ start next + routeSum θ finish next rest

theorem routeSum_gauge (θ : V → V → G) (s : V → G) (start finish : V)
    (sites : List V) :
    routeSum (gaugeShift θ s) finish start sites =
      routeSum θ finish start sites + s start - s finish := by
  induction sites generalizing start with
  | nil => rfl
  | cons next rest ih =>
    simp only [routeSum, ih, gaugeShift]
    abel

/-- On a closed route the two endpoint corrections cancel. -/
theorem cycleSum_gauge_invariant (θ : V → V → G) (s : V → G) (start : V)
    (sites : List V) :
    routeSum (gaugeShift θ s) start start sites = routeSum θ start start sites := by
  rw [routeSum_gauge, add_sub_cancel_right]

/-- Shifting just one endpoint changes a single link. -/
theorem single_link_not_gauge_invariant :
    ∃ (θ : Fin 3 → Fin 3 → ℤ) (s : Fin 3 → ℤ), gaugeShift θ s 0 1 ≠ θ 0 1 :=
  ⟨fun _ _ => 0, fun i => if i = 0 then 1 else 0, by decide⟩

end Resync

section Consensus

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Average the real phase at a site with those of its immediate neighbours. -/
noncomputable def consensusStep (x : V → ℝ) (i : V) : ℝ :=
  let sites := insert i (G.neighborFinset i)
  (∑ j ∈ sites, x j) / sites.card

theorem consensusStep_mem_interval (x : V → ℝ) {lo hi : ℝ}
    (hlo : ∀ j, lo ≤ x j) (hhi : ∀ j, x j ≤ hi) (i : V) :
    lo ≤ consensusStep G x i ∧ consensusStep G x i ≤ hi := by
  let sites := insert i (G.neighborFinset i)
  have hpos : 0 < (sites.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, Finset.mem_insert_self _ _⟩
  change lo ≤ (∑ j ∈ sites, x j) / sites.card ∧ (∑ j ∈ sites, x j) / sites.card ≤ hi
  constructor
  · apply (le_div_iff₀ hpos).mpr
    simpa [mul_comm] using (Finset.sum_le_sum (s := sites) fun j _ => hlo j)
  · apply (div_le_iff₀ hpos).mpr
    simpa [mul_comm] using (Finset.sum_le_sum (s := sites) fun j _ => hhi j)

/-- Every bound on pairwise phase differences is preserved, so the spread cannot grow. -/
theorem consensusStep_spread_le (x : V → ℝ) {D : ℝ} (hD : ∀ i j, x i - x j ≤ D)
    (i j : V) : consensusStep G x i - consensusStep G x j ≤ D := by
  have hbounds (k : V) := consensusStep_mem_interval G x (lo := x k - D) (hi := x k + D)
    (fun l => by linarith [hD k l]) (fun l => by linarith [hD l k]) i
  have hlower := (consensusStep_mem_interval G x
    (lo := consensusStep G x i - D) (hi := consensusStep G x i + D)
    (fun k => by linarith [(hbounds k).2])
    (fun k => by linarith [(hbounds k).1]) j).1
  linarith

end Consensus

end Unification.PulseCycle

namespace Unification

open DimensionalPulse

universe u

/-- A cycle runs the three beats in order. Serial composition retains both triples
and feeds the first resync record into the next multiply. -/
inductive PulseCycle : Type u → Type u → Type u → Type (u + 1)
  | beats {X M C R : Type u} (multiply : X → M) (compress : M → C) (resync : C → R) :
      PulseCycle X (X ⊕ (M ⊕ C)) R
  | comp {X Y R Z S : Type u} (first : PulseCycle X Y R) (next : PulseCycle R Z S) :
      PulseCycle X (Y ⊕ Z) S

namespace PulseCycle

/-- Interpret each beat as a pulse and sequence the beats using the primitive. -/
def toPulse {X Y R : Type u} : PulseCycle X Y R → Pulse X Y R
  | .beats m c r => (Pulse.ofCollapse m).pulse_comp
      ((Pulse.ofCollapse c).pulse_comp (Pulse.ofCollapse r))
  | .comp first next => first.toPulse.pulse_comp next.toPulse

@[simp] theorem beats_record {X M C R : Type u} (m : X → M) (c : M → C) (r : C → R)
    (x : X) : (beats m c r).toPulse.record x = r (c (m x)) :=
  rfl

@[simp] theorem comp_record {X Y R Z S : Type u} (a : PulseCycle X Y R)
    (b : PulseCycle R Z S) (x : X) :
    (a.comp b).toPulse.record x = b.toPulse.record (a.toPulse.record x) :=
  a.toPulse.pulse_comp_record b.toPulse x

theorem comp_code {X Y R Z S : Type u} (a : PulseCycle X Y R) (b : PulseCycle R Z S) :
    (a.comp b).toPulse.code = Setoid.comap a.toPulse.record b.toPulse.code :=
  a.toPulse.pulse_comp_code b.toPulse

theorem comp_coarsens {X Y R Z S : Type u} (a : PulseCycle X Y R) (b : PulseCycle R Z S) :
    a.toPulse.code ≤ (a.comp b).toPulse.code :=
  a.toPulse.pulse_comp_coarsens b.toPulse

/-- The matrix cycle takes a resync map on compressed records. -/
def matrixCycle {K R : Type u} [Field K] {m n p : ℕ} (resync : Matrix (Fin m) (Fin p) K → R) :
    PulseCycle (Matrix (Fin m) (Fin n) K × Matrix (Fin n) (Fin p) K)
      ((Matrix (Fin m) (Fin n) K × Matrix (Fin n) (Fin p) K) ⊕
        (PathTensor K m n p ⊕ Matrix (Fin m) (Fin p) K)) R :=
  .beats (fun AB => pathProducts AB.1 AB.2) contract resync

theorem matrixCycle_record {K R : Type u} [Field K] {m n p : ℕ}
    (resync : Matrix (Fin m) (Fin p) K → R)
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) :
    (matrixCycle (n := n) resync).toPulse.record (A, B) = resync (A * B) :=
  congrArg resync (contract_pathProducts A B)

/-- A concrete matrix cycle in which each column resyncs along the graph on rows. -/
noncomputable def matrixConsensusCycle {m n p : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] :=
  matrixCycle (n := n) (fun M : Matrix (Fin m) (Fin p) ℝ =>
    Matrix.of fun i k => consensusStep G (fun j => M j k) i)

theorem matrixConsensusCycle_spread_le {m n p : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (k : Fin p) {D : ℝ} (hD : ∀ i j, (A * B) i k - (A * B) j k ≤ D) (i j : Fin m) :
    let r := (matrixConsensusCycle G (n := n) (p := p)).toPulse.record (A, B)
    r i k - r j k ≤ D := by
  rw [matrixConsensusCycle, matrixCycle_record]
  exact consensusStep_spread_le G (fun l => (A * B) l k) hD i j

end PulseCycle

end Unification

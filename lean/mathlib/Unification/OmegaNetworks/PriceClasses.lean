-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceTriples
import Unification.OmegaNetworks.PriceSupport
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Basic.NNReal.Defs
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.Ring.Defs

/-! # Three labelled sites with two inputs and one output -/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle.Profile
open Compression.Spectral

abbrev Site := Option Bool

abbrev sides (X Y Z : Type) : Site → Type
  | some false => X
  | some true => Y
  | none => Z

variable {K X Y Z U V W : Type} [Field K]
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]

instance instSides : (s : Site) → Fintype (sides X Y Z s)
  | some false => inferInstanceAs (Fintype X)
  | some true => inferInstanceAs (Fintype Y)
  | none => inferInstanceAs (Fintype Z)

def tuple {L : Site → Type} (x : L (some false)) (y : L (some true)) (z : L none) : ∀ s, L s
  | some false => x
  | some true => y
  | none => z

@[simp] theorem tuple_eta {L : Site → Type} (x : ∀ s, L s) :
    tuple (x (some false)) (x (some true)) (x none) = x := by
  funext s
  rcases s with _ | (_ | _) <;> rfl

def triple (T : X → Y → Z → K) : Raw K Site :=
  Raw.ofTable (sides X Y Z) (fun x => T (x (some false)) (x (some true)) (x none))

def read (A : Raw K Site) (x : A.leg (some false)) (y : A.leg (some true)) (z : A.leg none) :=
  A.coeff (tuple x y z)

theorem prod_site (f : Site → K) : ∏ s, f s = f (some false) * f (some true) * f none := by
  rw [Fintype.prod_option, Fintype.prod_bool]
  ring

theorem read_apply (A : Raw K Site) (x : A.leg (some false)) (y : A.leg (some true)) (z : A.leg none) :
    read A x y z = ∑ i, A.factor i (some false) x * A.factor i (some true) y * A.factor i none z := by
  simp only [read, Raw.coeff, prod_site, tuple]

theorem read_triple (T : X → Y → Z → K) : read (triple T) = T := by
  funext x y z
  exact Raw.coeff_ofTable _ _ _

theorem triple_read (A : Raw K Site) : Tensor.ofRaw (triple (read A)) = Tensor.ofRaw A := by
  let e (s : Site) : (triple (read A)).leg s ≃ A.leg s := match s with
    | none => Equiv.refl _
    | some false => Equiv.refl _
    | some true => Equiv.refl _
  refine Tensor.ofRaw_eq (Raw.equiv_coeff e fun x => ?_)
  refine (Raw.coeff_ofTable _ _ x).trans ?_
  apply congrArg A.coeff
  funext s
  rcases s with _ | (_ | _) <;> rfl

private def coordinates (L : Site → Type) :
    L (some false) × L (some true) × L none ≃ (∀ s, L s) where
  toFun p := tuple p.1 p.2.1 p.2.2
  invFun x := (x (some false), x (some true), x none)
  left_inv _ := rfl
  right_inv _ := tuple_eta _

theorem restricts_triple (A : X → Y → Z → K) (B : U → V → W → K)
    (f : U → X → K) (g : V → Y → K) (h : W → Z → K)
    (he : ∀ u v w, B u v w = ∑ x, ∑ y, ∑ z, f u x * g v y * h w z * A x y z) :
    (triple A).Restricts (triple B) := by
  let L (s : Site) : (triple B).leg s → (triple A).leg s → K := match s with
    | none => h
    | some false => f
    | some true => g
  refine (Raw.restricts_iff _ _).mpr ⟨L, fun x => ?_⟩
  rw [← (coordinates (triple A).leg).sum_comp]
  simp only [Fintype.sum_prod_type, prod_site]
  refine (Raw.coeff_ofTable _ _ x).trans ((he _ _ _).trans ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  exact congrArg _ (congrFun (congrFun (congrFun (read_triple A).symm i) j) k)

end Unification.OmegaNetworks.Circuit.Rectangle.Profile
end

/-! # Finite row inequalities for ordered polynomial multiplication -/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle.Profile
open Compression.Spectral

variable (K : Type) [Field K]

def convolution (a b : ℕ) (x : Fin a) (y : Fin b) (z : Fin (a + b - 1)) : K :=
  if x.val + y.val = z.val then 1 else 0

def binary (a b : ℕ) := Tensor.ofRaw (triple (convolution K a b))

def reverseOutput (a b : ℕ) := Tensor.ofRaw (triple (fun x z y => convolution K a b x y z))

/-- The finite determinant and tripling inequalities, in degree indices. -/
def BinaryLaw : Prop :=
  ∀ (f : Tensor K Site →+* NNReal), Monotone f → ∀ p : ℝ, 0 < p →
    (f (Tensor.wire K (some true) none 2) : ℝ) = (2 : ℝ) ^ p → ∀ m : ℕ,
    Row (fun n => (f (binary K (m + 1) (n + 1)) : ℝ) ^ (1 / p))
      (fun n => (f (reverseOutput K (m + 1) (n + 1)) : ℝ) ^ (1 / p)) m

end Unification.OmegaNetworks.Circuit.Rectangle.Profile
end

/-!
# Choosing coefficients for the upper bound

The tensor semiring is monomorphic. To reuse it without assuming
characteristic zero, choose an algebraically closed counterexample if one
exists. The tensor argument only uses the field operations and algebraic closure.
-/

noncomputable section

namespace Unification.OmegaNetworks.Circuit

structure ClosedField where
  carrier : Type
  [field : Field carrier]
  [closed : IsAlgClosed carrier]

attribute [instance] ClosedField.field ClosedField.closed

instance : Nonempty ClosedField := ⟨⟨AlgebraicClosure ℚ⟩⟩

def Rectangle.DiscreteBound (F : Type*) [Field F] : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C →
    Rectangle.exponent F ((A : ℝ) * B) ((A : ℝ) * C) ((B : ℝ) * C) ≤ ((A : ℝ) + B + C) ^ 2 / 4

structure Fulfills (F : Type) [Field F] : Prop where
  discrete : Rectangle.DiscreteBound F
  binary : Rectangle.Profile.BinaryLaw F

def candidate : ClosedField :=
  Classical.epsilon (fun k : ClosedField => ¬ Fulfills k.carrier)

abbrev Coeff := candidate.carrier

theorem closed_laws (h : Fulfills Coeff) (K : Type) [Field K] [IsAlgClosed K] :
    Fulfills K := by
  by_contra bad
  have ex : ∃ k : ClosedField, ¬ Fulfills k.carrier := ⟨⟨K⟩, bad⟩
  exact Classical.epsilon_spec ex h

theorem exists_nonzero_nodes {F : Type*} [Field F] [Infinite F] (n : ℕ) :
    ∃ nodes : Fin n → F, Function.Injective nodes ∧ ∀ i, nodes i ≠ 0 := by
  let e : Fin n ↪ ({0}ᶜ : Set F) :=
    Fin.valEmbedding.trans ((Set.finite_singleton (0 : F)).infinite_compl.natEmbedding _)
  exact ⟨fun i => e i, Subtype.val_injective.comp e.injective, fun i => (e i).property⟩

end Unification.OmegaNetworks.Circuit

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

noncomputable section

/-!
# Concrete finite tensors and mutual restriction

Representatives use natural-number dimensions, so the quotient is a small type.
The relation is witnessed by the three actual local coefficient matrices. In
particular, no rank or restriction oracle occurs in this definition.
-/

open scoped BigOperators
open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper

namespace CoefficientTensor

variable {X Y Z U V W X' Y' Z' : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]

/-- `Restricts A B` means that the source `A` restricts to the target `B`. -/
def Restricts (A : Tensor Coeff X Y Z) (B : Tensor Coeff U V W) : Prop :=
  ∃ (a : U → X → Coeff) (b : V → Y → Coeff) (c : W → Z → Coeff),
    B = Tensor.restrict a b c A

theorem Restricts.refl (A : Tensor Coeff X Y Z) : Restricts A A := by
  classical
  exact ⟨_, _, _, (Tensor.restrict_identity A).symm⟩

theorem Restricts.trans [Fintype U] [Fintype V] [Fintype W]
    {A : Tensor Coeff X Y Z} {B : Tensor Coeff U V W} {C : Tensor Coeff X' Y' Z'}
    (hAB : Restricts A B) (hBC : Restricts B C) : Restricts A C := by
  rcases hAB with ⟨a, b, c, rfl⟩
  rcases hBC with ⟨d, e, f, rfl⟩
  exact ⟨Tensor.composeRestrictionMatrix d a, Tensor.composeRestrictionMatrix e b,
    Tensor.composeRestrictionMatrix f c, Tensor.restrict_restrict a b c d e f A⟩

theorem Restricts.pullback (A : Tensor Coeff X Y Z)
    (f : U → X) (g : V → Y) (h : W → Z) :
    Restricts A (Tensor.pullback f g h A) := by
  classical
  exact ⟨_, _, _, Tensor.pullback_eq_restrict f g h A⟩

theorem Restricts.rankAtMost {A : Tensor Coeff X Y Z} {B : Tensor Coeff U V W}
    {r : ℕ} (hAB : Restricts A B) (hA : Tensor.RankAtMost A r) :
    Tensor.RankAtMost B r := by
  rcases hAB with ⟨a, b, c, rfl⟩
  exact hA.restrict a b c

end CoefficientTensor

/-- A finite coefficient tensor with an explicit dimension on every leg. -/
structure TensorRep where
  xDim : ℕ
  yDim : ℕ
  zDim : ℕ
  coeff : Tensor Coeff (Fin xDim) (Fin yDim) (Fin zDim)

namespace TensorRep

/-- Encode arbitrary finite coordinates by their canonical finite enumeration. -/
noncomputable def ofTensor {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) : TensorRep where
  xDim := Fintype.card X
  yDim := Fintype.card Y
  zDim := Fintype.card Z
  coeff := Tensor.pullback (Fintype.equivFin X).symm
    (Fintype.equivFin Y).symm (Fintype.equivFin Z).symm T

def Restricts (A B : TensorRep) : Prop := CoefficientTensor.Restricts A.coeff B.coeff

theorem Restricts.refl (A : TensorRep) : Restricts A A :=
  CoefficientTensor.Restricts.refl A.coeff

theorem Restricts.trans {A B C : TensorRep}
    (hAB : Restricts A B) (hBC : Restricts B C) : Restricts A C :=
  CoefficientTensor.Restricts.trans hAB hBC

theorem restricts_ofTensor {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) :
    CoefficientTensor.Restricts T (ofTensor T).coeff :=
  CoefficientTensor.Restricts.pullback T _ _ _

theorem ofTensor_restricts {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) :
    CoefficientTensor.Restricts (ofTensor T).coeff T := by
  have h := CoefficientTensor.Restricts.pullback (ofTensor T).coeff
    (Fintype.equivFin X) (Fintype.equivFin Y) (Fintype.equivFin Z)
  have heq : Tensor.pullback (Fintype.equivFin X) (Fintype.equivFin Y)
      (Fintype.equivFin Z) (ofTensor T).coeff = T := by
    funext x y z
    simp only [ofTensor, Tensor.pullback, Equiv.symm_apply_apply]
  rcases h with ⟨a, b, c, hc⟩
  exact ⟨a, b, c, heq.symm.trans hc⟩

theorem Restricts.ofTensor {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor Coeff X Y Z} {U' : Tensor Coeff U V W}
    (h : CoefficientTensor.Restricts T U') : Restricts (ofTensor T) (ofTensor U') :=
  (ofTensor_restricts T).trans (h.trans (restricts_ofTensor U'))

/-- Mutual actual restriction, allowing unused or zero coordinates. -/
def Equivalent (A B : TensorRep) : Prop := Restricts A B ∧ Restricts B A

instance mutualRestriction : Setoid TensorRep where
  r := Equivalent
  iseqv := ⟨fun A => ⟨.refl A, .refl A⟩,
    fun h => ⟨h.2, h.1⟩,
    fun hAB hBC => ⟨hAB.1.trans hBC.1, hBC.2.trans hAB.2⟩⟩

theorem equivalent_ofTensor_coeff (A : TensorRep) : Equivalent (ofTensor A.coeff) A :=
  ⟨ofTensor_restricts A.coeff, restricts_ofTensor A.coeff⟩

end TensorRep

/-- The actual finite-tensor restriction quotient under local restrictions. -/
def TensorClass := Quotient TensorRep.mutualRestriction

namespace TensorClass

def ofRep (A : TensorRep) : TensorClass := Quotient.mk _ A

noncomputable def ofTensor {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) : TensorClass := ofRep (TensorRep.ofTensor T)

theorem ofRep_eq {A B : TensorRep} (h : TensorRep.Equivalent A B) :
    ofRep A = ofRep B := Quotient.sound h

theorem ofTensor_coeff (A : TensorRep) : ofTensor A.coeff = ofRep A :=
  ofRep_eq (TensorRep.equivalent_ofTensor_coeff A)

theorem ofTensor_eq {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor Coeff X Y Z} {S : Tensor Coeff U V W}
    (hTS : CoefficientTensor.Restricts T S)
    (hST : CoefficientTensor.Restricts S T) : ofTensor T = ofTensor S :=
  ofRep_eq ⟨TensorRep.Restricts.ofTensor hTS, TensorRep.Restricts.ofTensor hST⟩

theorem ofTensor_pullback_equiv {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor Coeff X Y Z) (f : U ≃ X) (g : V ≃ Y) (h : W ≃ Z) :
    ofTensor (Tensor.pullback f g h T) = ofTensor T := by
  apply ofTensor_eq
  · have h' := CoefficientTensor.Restricts.pullback (Tensor.pullback f g h T)
      f.symm g.symm h.symm
    have heq : Tensor.pullback f.symm g.symm h.symm (Tensor.pullback f g h T) = T := by
      funext x y z
      simp only [Tensor.pullback, Equiv.apply_symm_apply]
    rw [heq] at h'
    exact h'
  · exact CoefficientTensor.Restricts.pullback T f g h

instance : LE TensorClass where
  le A B := Quotient.liftOn₂ A B (fun a b => TensorRep.Restricts b a) (by
    intro A B A' B' hA hB
    apply propext
    exact ⟨fun h => hB.2.trans (h.trans hA.1),
      fun h => hB.1.trans (h.trans hA.2)⟩)

instance : PartialOrder TensorClass where
  le := (· ≤ ·)
  le_refl := by
    intro A
    induction A using Quotient.inductionOn with | h a =>
      exact TensorRep.Restricts.refl a
  le_trans := by
    intro A B C
    induction A using Quotient.inductionOn with | h A =>
      induction B using Quotient.inductionOn with | h B =>
        induction C using Quotient.inductionOn with | h C =>
          exact fun hAB hBC => TensorRep.Restricts.trans hBC hAB
  le_antisymm := by
    intro A B
    induction A using Quotient.inductionOn with | h A =>
      induction B using Quotient.inductionOn with | h B =>
        exact fun hAB hBA => Quotient.sound ⟨hBA, hAB⟩

theorem ofTensor_le {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor Coeff X Y Z} {S : Tensor Coeff U V W}
    (h : CoefficientTensor.Restricts T S) : ofTensor S ≤ ofTensor T :=
  TensorRep.Restricts.ofTensor h

end TensorClass
end Unification.OmegaNetworks.Circuit.Upper

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

noncomputable section

/-!
# Heterogeneous direct sums and restrictions

The two summands retain separate coordinates on every leg. Cross coefficients
are zero, and block diagonal local matrices give actual restriction witnesses.
-/

open scoped BigOperators
open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper.CoefficientTensor

section Algebra

variable {K X Y Z U V W X' Y' Z' U' V' W' : Type*} [CommSemiring K]

/-- Direct sum of tensors whose three coordinate spaces may all differ. -/
def blockSum (T : Tensor K X Y Z) (S : Tensor K U V W) :
    Tensor K (X ⊕ U) (Y ⊕ V) (Z ⊕ W)
  | .inl x, .inl y, .inl z => T x y z
  | .inr u, .inr v, .inr w => S u v w
  | _, _, _ => 0

/-- Block diagonal local coefficient matrix, with no cross-summand maps. -/
def blockMatrix (A : X' → X → K) (D : U' → U → K) :
    (X' ⊕ U') → (X ⊕ U) → K
  | .inl x', .inl x => A x' x
  | .inr u', .inr u => D u' u
  | _, _ => 0

/-- Independent restrictions on the two summands combine into one restriction
on their full direct sum, including every vanishing cross coefficient. -/
theorem restrict_blockSum
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (A : X' → X → K) (B : Y' → Y → K) (C : Z' → Z → K)
    (D : U' → U → K) (E : V' → V → K) (F : W' → W → K)
    (T : Tensor K X Y Z) (S : Tensor K U V W) :
    Tensor.restrict (blockMatrix A D) (blockMatrix B E) (blockMatrix C F)
      (blockSum T S) = blockSum (Tensor.restrict A B C T) (Tensor.restrict D E F S) := by
  funext x y z
  rcases x with x | u <;> rcases y with y | v <;> rcases z with z | w <;>
    simp [Tensor.restrict, blockSum, blockMatrix, Fintype.sum_sum_type]

end Algebra

section Restriction

variable {X Y Z U V W X' Y' Z' U' V' W' : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]
variable [Fintype U] [Fintype V] [Fintype W]

/-- Restriction is compatible with heterogeneous tensor direct sums. -/
theorem Restricts.blockSum
    {T : Tensor Coeff X Y Z} {T' : Tensor Coeff X' Y' Z'}
    {S : Tensor Coeff U V W} {S' : Tensor Coeff U' V' W'}
    (hT : Restricts T T') (hS : Restricts S S') :
    Restricts (blockSum T S) (blockSum T' S') := by
  rcases hT with ⟨A, B, C, rfl⟩
  rcases hS with ⟨D, E, F, rfl⟩
  exact ⟨blockMatrix A D, blockMatrix B E, blockMatrix C F,
    (restrict_blockSum A B C D E F T S).symm⟩

/-- Restriction is compatible with tensor products through the actual products
of the three local coefficient matrices. -/
theorem Restricts.product
    {T : Tensor Coeff X Y Z} {T' : Tensor Coeff X' Y' Z'}
    {S : Tensor Coeff U V W} {S' : Tensor Coeff U' V' W'}
    (hT : Restricts T T') (hS : Restricts S S') :
    Restricts (Tensor.product T S) (Tensor.product T' S') := by
  rcases hT with ⟨A, B, C, rfl⟩
  rcases hS with ⟨D, E, F, rfl⟩
  exact ⟨fun x u => A x.1 u.1 * D x.2 u.2,
    fun y v => B y.1 v.1 * E y.2 v.2,
    fun z w => C z.1 w.1 * F z.2 w.2,
    (Tensor.restrict_product A B C D E F T S).symm⟩

end Restriction

end Unification.OmegaNetworks.Circuit.Upper.CoefficientTensor

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

noncomputable section

/-!
# The semiring of actual finite tensors

Every law is obtained from an explicit coordinate relabeling. The quotient
identifies mutual restriction, not numerical ranks or an abstract tensor model.
-/

open Unification.OmegaNetworks.Triples
open Unification.OmegaNetworks.Circuit.Upper.CoefficientTensor
open scoped NNReal

namespace Unification.OmegaNetworks.Circuit.Upper.TensorClass

noncomputable instance : Add TensorClass where
  add A B := Quotient.liftOn₂ A B
    (fun a b => ofTensor (blockSum a.coeff b.coeff)) (by
      intro a b a' b' ha hb
      exact ofTensor_eq (ha.1.blockSum hb.1) (ha.2.blockSum hb.2))

noncomputable instance : Mul TensorClass where
  mul A B := Quotient.liftOn₂ A B
    (fun a b => ofTensor (Tensor.product a.coeff b.coeff)) (by
      intro a b a' b' ha hb
      exact ofTensor_eq (ha.1.product hb.1) (ha.2.product hb.2))

def emptyTensor : Tensor Coeff Empty Empty Empty := fun x => nomatch x
def unitTensor : Tensor Coeff PUnit.{1} PUnit.{1} PUnit.{1} := fun _ _ _ => 1

noncomputable instance : Zero TensorClass := ⟨ofTensor emptyTensor⟩
noncomputable instance : One TensorClass := ⟨ofTensor unitTensor⟩

theorem ofTensor_add {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor Coeff X Y Z) (S : Tensor Coeff U V W) :
    ofTensor T + ofTensor S = ofTensor (blockSum T S) := by
  apply ofTensor_eq
  · exact (TensorRep.ofTensor_restricts T).blockSum (TensorRep.ofTensor_restricts S)
  · exact (TensorRep.restricts_ofTensor T).blockSum (TensorRep.restricts_ofTensor S)

theorem ofTensor_mul {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor Coeff X Y Z) (S : Tensor Coeff U V W) :
    ofTensor T * ofTensor S = ofTensor (Tensor.product T S) := by
  apply ofTensor_eq
  · exact (TensorRep.ofTensor_restricts T).product (TensorRep.ofTensor_restricts S)
  · exact (TensorRep.restricts_ofTensor T).product (TensorRep.restricts_ofTensor S)

private theorem add_comm_aux (A B : TensorClass) : A + B = B + A := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      change ofRep a + ofRep b = ofRep b + ofRep a
      rw [← ofTensor_coeff a, ← ofTensor_coeff b, ofTensor_add, ofTensor_add]
      have heq : Tensor.pullback (Equiv.sumComm _ _) (Equiv.sumComm _ _)
          (Equiv.sumComm _ _) (blockSum b.coeff a.coeff) = blockSum a.coeff b.coeff := by
        funext x y z
        rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> rfl
      rw [← heq]
      exact ofTensor_pullback_equiv _ _ _ _

private theorem add_assoc_aux (A B C : TensorClass) : (A + B) + C = A + (B + C) := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      induction C using Quotient.inductionOn with | h c =>
        change (ofRep a + ofRep b) + ofRep c = ofRep a + (ofRep b + ofRep c)
        rw [← ofTensor_coeff a, ← ofTensor_coeff b, ← ofTensor_coeff c]
        simp only [ofTensor_add]
        have heq : Tensor.pullback (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)
            (Equiv.sumAssoc _ _ _) (blockSum a.coeff (blockSum b.coeff c.coeff)) =
            blockSum (blockSum a.coeff b.coeff) c.coeff := by
          funext x y z
          rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
            rcases z with (z | z) | z <;> rfl
        rw [← heq]
        exact ofTensor_pullback_equiv _ _ _ _

private theorem zero_add_aux (A : TensorClass) : 0 + A = A := by
  induction A using Quotient.inductionOn with | h a =>
    change 0 + ofRep a = ofRep a
    rw [← ofTensor_coeff a]
    change ofTensor emptyTensor + ofTensor a.coeff = _
    rw [ofTensor_add]
    have heq : Tensor.pullback (Equiv.emptySum Empty _) (Equiv.emptySum Empty _)
        (Equiv.emptySum Empty _) a.coeff = blockSum emptyTensor a.coeff := by
      funext x y z
      rcases x with x | x
      · exact x.elim
      rcases y with y | y
      · exact y.elim
      rcases z with z | z
      · exact z.elim
      rfl
    rw [← heq]
    exact ofTensor_pullback_equiv _ _ _ _

private theorem mul_comm_aux (A B : TensorClass) : A * B = B * A := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      change ofRep a * ofRep b = ofRep b * ofRep a
      rw [← ofTensor_coeff a, ← ofTensor_coeff b, ofTensor_mul, ofTensor_mul]
      have heq : Tensor.pullback (Equiv.prodComm _ _) (Equiv.prodComm _ _)
          (Equiv.prodComm _ _) (Tensor.product b.coeff a.coeff) =
          Tensor.product a.coeff b.coeff := by
        funext x y z
        exact mul_comm _ _
      rw [← heq]
      exact ofTensor_pullback_equiv _ _ _ _

private theorem mul_assoc_aux (A B C : TensorClass) : (A * B) * C = A * (B * C) := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      induction C using Quotient.inductionOn with | h c =>
        change (ofRep a * ofRep b) * ofRep c = ofRep a * (ofRep b * ofRep c)
        rw [← ofTensor_coeff a, ← ofTensor_coeff b, ← ofTensor_coeff c]
        simp only [ofTensor_mul]
        have heq : Tensor.pullback (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
            (Equiv.prodAssoc _ _ _) (Tensor.product a.coeff (Tensor.product b.coeff c.coeff)) =
            Tensor.product (Tensor.product a.coeff b.coeff) c.coeff := by
          funext x y z
          exact (mul_assoc _ _ _).symm
        rw [← heq]
        exact ofTensor_pullback_equiv _ _ _ _

private theorem one_mul_aux (A : TensorClass) : 1 * A = A := by
  induction A using Quotient.inductionOn with | h a =>
    change 1 * ofRep a = ofRep a
    rw [← ofTensor_coeff a]
    change ofTensor unitTensor * ofTensor a.coeff = _
    rw [ofTensor_mul]
    have heq : Tensor.pullback (Equiv.punitProd _) (Equiv.punitProd _)
        (Equiv.punitProd _) a.coeff = Tensor.product unitTensor a.coeff := by
      funext x y z
      exact (one_mul _).symm
    rw [← heq]
    exact ofTensor_pullback_equiv _ _ _ _

private theorem zero_mul_aux (A : TensorClass) : 0 * A = 0 := by
  induction A using Quotient.inductionOn with | h a =>
    change 0 * ofRep a = 0
    rw [← ofTensor_coeff a]
    change ofTensor emptyTensor * ofTensor a.coeff = ofTensor emptyTensor
    rw [ofTensor_mul]
    apply ofTensor_eq
    · refine ⟨fun x => x.elim, fun y => y.elim, fun z => z.elim, ?_⟩
      funext x
      exact x.elim
    · refine ⟨fun x => x.1.elim, fun y => y.1.elim, fun z => z.1.elim, ?_⟩
      funext x
      exact x.1.elim

private theorem left_distrib_aux (A B C : TensorClass) : A * (B + C) = A * B + A * C := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      induction C using Quotient.inductionOn with | h c =>
        change ofRep a * (ofRep b + ofRep c) = ofRep a * ofRep b + ofRep a * ofRep c
        rw [← ofTensor_coeff a, ← ofTensor_coeff b, ← ofTensor_coeff c]
        simp only [ofTensor_add, ofTensor_mul]
        have heq : Tensor.pullback (Equiv.prodSumDistrib _ _ _) (Equiv.prodSumDistrib _ _ _)
            (Equiv.prodSumDistrib _ _ _)
            (blockSum (Tensor.product a.coeff b.coeff) (Tensor.product a.coeff c.coeff)) =
            Tensor.product a.coeff (blockSum b.coeff c.coeff) := by
          funext x y z
          rcases x with ⟨x, x'⟩
          rcases y with ⟨y, y'⟩
          rcases z with ⟨z, z'⟩
          rcases x' with x' | x' <;> rcases y' with y' | y' <;> rcases z' with z' | z' <;>
            simp [Tensor.pullback, Tensor.product, blockSum, Equiv.prodSumDistrib]
        rw [← heq]
        exact ofTensor_pullback_equiv _ _ _ _

noncomputable instance : CommSemiring TensorClass where
  add := (· + ·)
  mul := (· * ·)
  zero := 0
  one := 1
  nsmul := nsmulRec
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  add_assoc := add_assoc_aux
  add_comm := add_comm_aux
  zero_add := zero_add_aux
  add_zero A := by rw [add_comm_aux]; exact zero_add_aux A
  mul_assoc := mul_assoc_aux
  mul_comm := mul_comm_aux
  one_mul := one_mul_aux
  mul_one A := by rw [mul_comm_aux]; exact one_mul_aux A
  zero_mul := zero_mul_aux
  mul_zero A := by rw [mul_comm_aux]; exact zero_mul_aux A
  left_distrib := left_distrib_aux
  right_distrib A B C := by
    rw [mul_comm_aux, left_distrib_aux, mul_comm_aux C A, mul_comm_aux C B]

theorem add_mono {A B C D : TensorClass} (hAB : A ≤ B) (hCD : C ≤ D) :
    A + C ≤ B + D := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      induction C using Quotient.inductionOn with | h c =>
        induction D using Quotient.inductionOn with | h d =>
          exact TensorRep.Restricts.ofTensor (hAB.blockSum hCD)

theorem mul_mono {A B C D : TensorClass} (hAB : A ≤ B) (hCD : C ≤ D) :
    A * C ≤ B * D := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      induction C using Quotient.inductionOn with | h c =>
        induction D using Quotient.inductionOn with | h d =>
          exact TensorRep.Restricts.ofTensor (hAB.product hCD)

theorem zero_le (A : TensorClass) : 0 ≤ A := by
  induction A using Quotient.inductionOn with | h a =>
    change 0 ≤ ofRep a
    rw [← ofTensor_coeff a]
    apply ofTensor_le
    refine ⟨fun x => x.elim, fun y => y.elim, fun z => z.elim, ?_⟩
    funext x
    exact x.elim

/-- Normalized additive multiplicative monotone quantities on actual tensor
classes. This definition asserts no existence theorem. -/
structure Character where
  toHom : TensorClass →+* ℝ≥0
  monotone' : Monotone toHom

noncomputable instance : CoeFun Character (fun _ => TensorClass → ℝ≥0) := ⟨fun f => f.toHom⟩

@[simp] theorem Character.map_mul (f : Character) (A B : TensorClass) :
    f (A * B) = f A * f B := f.toHom.map_mul A B

end Unification.OmegaNetworks.Circuit.Upper.TensorClass

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

noncomputable section

/-!
# Actual finite tensor rank

The natural tensor is the diagonal coefficient tensor. Its local restrictions
are exactly the tensors with the corresponding number of rank-one terms.
Every finite coefficient tensor has such a decomposition, obtained by expanding
its individual coefficients. Exact rank is therefore a genuine minimum.
-/

open scoped BigOperators
open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper
namespace CoefficientTensor

/-- The diagonal tensor with `n` independent scalar products. -/
def natTensor (n : ℕ) : Tensor Coeff (Fin n) (Fin n) (Fin n) :=
  fun x y z => if x = y ∧ x = z then 1 else 0

theorem restrict_natTensor {X Y Z : Type*} (n : ℕ)
    (a : X → Fin n → Coeff) (b : Y → Fin n → Coeff) (c : Z → Fin n → Coeff) :
    Tensor.restrict a b c (natTensor n) =
      fun x y z => ∑ i, a x i * b y i * c z i := by
  classical
  funext x y z
  simp [Tensor.restrict, natTensor, mul_ite, ite_and]

theorem rankAtMost_natTensor (n : ℕ) : Tensor.RankAtMost (natTensor n) n := by
  classical
  refine ⟨fun i x => if i = x then 1 else 0,
    fun i y => if i = y then 1 else 0,
    fun i z => if i = z then 1 else 0, ?_⟩
  funext x y z
  by_cases hxy : x = y <;> by_cases hxz : x = z <;>
    simp_all [natTensor, Tensor.rankOne, mul_ite, eq_comm]

/-- This equivalence exposes all three local matrices of the restriction. -/
theorem rankAtMost_iff_natTensor_restricts {X Y Z : Type*}
    (T : Tensor Coeff X Y Z) (n : ℕ) :
    Tensor.RankAtMost T n ↔ Restricts (natTensor n) T := by
  constructor
  · rintro ⟨a, b, c, h⟩
    refine ⟨fun x i => a i x, fun y i => b i y, fun z i => c i z, ?_⟩
    simpa only [restrict_natTensor, Tensor.rankOne] using h
  · intro h
    exact h.rankAtMost (rankAtMost_natTensor n)

/-- The diagonal tensor on a sum of dimensions separates into its two blocks
under the actual standard bijection of finite coordinate sets. -/
theorem natTensor_add_pullback (r s : ℕ) :
    Tensor.pullback (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s))
      finSumFinEquiv finSumFinEquiv (natTensor (r + s)) =
      blockSum (natTensor r) (natTensor s) := by
  funext x y z
  simp only [Tensor.pullback, natTensor, Equiv.apply_eq_iff_eq]
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp [blockSum, natTensor]

variable {X Y Z U V W : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Expand each actual coefficient into a separate rank-one tensor. -/
theorem rankAtMost_card (T : Tensor Coeff X Y Z) :
    Tensor.RankAtMost T (Fintype.card (X × Y × Z)) := by
  classical
  let a : (X × Y × Z) → X → Coeff :=
    fun p x => if p.1 = x then T p.1 p.2.1 p.2.2 else 0
  let b : (X × Y × Z) → Y → Coeff := fun p y => if p.2.1 = y then 1 else 0
  let c : (X × Y × Z) → Z → Coeff := fun p z => if p.2.2 = z then 1 else 0
  have h := Tensor.rankAtMost_sum_rankOne a b c
  have heq : (fun x y z => ∑ p, Tensor.rankOne (a p) (b p) (c p) x y z) = T := by
    funext x y z
    simp [a, b, c, Tensor.rankOne, Fintype.sum_prod_type, mul_ite]
  rwa [heq] at h

theorem rankAtMost_finite (T : Tensor Coeff X Y Z) :
    ∃ n : ℕ, Tensor.RankAtMost T n :=
  ⟨_, rankAtMost_card T⟩

/-- Selecting the first coordinates realizes the usual comparison of diagonal
tensors by actual local coefficient matrices. -/
theorem natTensor_restricts_of_le {r s : ℕ} (h : r ≤ s) :
    Restricts (natTensor s) (natTensor r) := by
  have hp := Restricts.pullback (natTensor s) (Fin.castLE h) (Fin.castLE h) (Fin.castLE h)
  have heq : Tensor.pullback (Fin.castLE h) (Fin.castLE h) (Fin.castLE h)
      (natTensor s) = natTensor r := by
    funext x y z
    simp [Tensor.pullback, natTensor, Fin.ext_iff]
  rwa [heq] at hp

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem rankAtMost_mono {T : Tensor Coeff X Y Z} {r s : ℕ}
    (hT : Tensor.RankAtMost T r) (hrs : r ≤ s) : Tensor.RankAtMost T s := by
  apply (rankAtMost_iff_natTensor_restricts T s).mpr
  exact (natTensor_restricts_of_le hrs).trans
    ((rankAtMost_iff_natTensor_restricts T r).mp hT)

/-- A nonzero coefficient can be selected and rescaled to obtain the scalar
unit tensor. No nonzero-rank assumption replaces this actual restriction. -/
theorem nonzero_restricts_natTensor_one {T : Tensor Coeff X Y Z} (hT : T ≠ 0) :
    Restricts T (natTensor 1) := by
  classical
  have hex : ∃ x y z, T x y z ≠ 0 := by
    by_contra h
    apply hT
    funext x y z
    exact Classical.byContradiction (fun hn => h ⟨x, y, z, hn⟩)
  obtain ⟨x, y, z, hxyz⟩ := hex
  refine ⟨fun _ i => if i = x then (T x y z)⁻¹ else 0,
    fun _ j => if j = y then 1 else 0,
    fun _ k => if k = z then 1 else 0, ?_⟩
  funext i j k
  have hij : i = j := Subsingleton.elim _ _
  have hik : i = k := Subsingleton.elim _ _
  subst j
  subst k
  simp [Tensor.restrict, natTensor, ite_mul, mul_ite, hxyz]

/-- The least size of an actual rank-one decomposition. -/
noncomputable def rank (T : Tensor Coeff X Y Z) : ℕ := by
  classical
  exact Nat.find (rankAtMost_finite T)

theorem rank_spec (T : Tensor Coeff X Y Z) : Tensor.RankAtMost T (rank T) := by
  classical
  exact Nat.find_spec (rankAtMost_finite T)

theorem rank_le_iff (T : Tensor Coeff X Y Z) (n : ℕ) :
    rank T ≤ n ↔ Tensor.RankAtMost T n := by
  classical
  constructor
  · exact rankAtMost_mono (rank_spec T)
  · exact Nat.find_min' (rankAtMost_finite T)

theorem rank_mono [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor Coeff X Y Z} {S : Tensor Coeff U V W} (h : Restricts T S) :
    rank S ≤ rank T :=
  (rank_le_iff S _).mpr (h.rankAtMost (rank_spec T))

theorem rank_eq_zero_iff (T : Tensor Coeff X Y Z) : rank T = 0 ↔ T = 0 := by
  constructor
  · intro h
    have hr := rank_spec T
    rw [h] at hr
    rcases hr with ⟨a, b, c, heq⟩
    funext x y z
    simpa using congrFun (congrFun (congrFun heq x) y) z
  · rintro rfl
    exact Nat.eq_zero_of_le_zero
      ((rank_le_iff (0 : Tensor Coeff X Y Z) 0).mpr Tensor.rankAtMost_zero)

end CoefficientTensor

namespace TensorRep

noncomputable def rank (T : TensorRep) : ℕ := CoefficientTensor.rank T.coeff

theorem Restricts.rank_le {A B : TensorRep} (h : Restricts A B) : rank B ≤ rank A :=
  CoefficientTensor.rank_mono h

theorem Equivalent.rank_eq {A B : TensorRep} (h : Equivalent A B) : rank A = rank B :=
  Nat.le_antisymm h.2.rank_le h.1.rank_le

end TensorRep

namespace TensorClass

theorem ofTensor_natTensor_add (r s : ℕ) :
    ofTensor (CoefficientTensor.natTensor (r + s)) =
      ofTensor (CoefficientTensor.blockSum
        (CoefficientTensor.natTensor r) (CoefficientTensor.natTensor s)) := by
  have h := ofTensor_pullback_equiv (CoefficientTensor.natTensor (r + s))
    (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s)) finSumFinEquiv finSumFinEquiv
  rw [CoefficientTensor.natTensor_add_pullback] at h
  exact h.symm

theorem ofTensor_natTensor_one :
    ofTensor (CoefficientTensor.natTensor 1) =
      ofTensor (fun (_ _ _ : PUnit) => (1 : Coeff)) := by
  let e : PUnit ≃ Fin 1 := Equiv.ofUnique _ _
  have h := ofTensor_pullback_equiv (CoefficientTensor.natTensor 1) e e e
  have heq : Tensor.pullback e e e (CoefficientTensor.natTensor 1) =
      fun (_ _ _ : PUnit) => (1 : Coeff) := by
    funext x y z
    have hxy : x = y := Subsingleton.elim _ _
    have hxz : x = z := Subsingleton.elim _ _
    subst y
    subst z
    simp [Tensor.pullback, CoefficientTensor.natTensor]
  rw [heq] at h
  exact h.symm

theorem ofTensor_natTensor_zero :
    ofTensor (CoefficientTensor.natTensor 0) =
      ofTensor (0 : Tensor Coeff Empty Empty Empty) := by
  apply ofTensor_eq
  · refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_⟩
    funext x
    exact Empty.elim x
  · refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_⟩
    funext x
    exact Fin.elim0 x

/-- Exact rank is invariant under mutual local restriction. -/
noncomputable def rank : TensorClass → ℕ :=
  Quotient.lift TensorRep.rank (fun _ _ h => h.rank_eq)

theorem rank_mono {A B : TensorClass} (h : A ≤ B) : rank A ≤ rank B := by
  induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
      exact TensorRep.Restricts.rank_le h

theorem rank_ofTensor {X Y Z : Type*} (T : Tensor Coeff X Y Z) [Fintype X] [Fintype Y] [Fintype Z] :
    rank (ofTensor T) = CoefficientTensor.rank T := by
  apply Nat.le_antisymm
  · exact CoefficientTensor.rank_mono (TensorRep.restricts_ofTensor T)
  · exact CoefficientTensor.rank_mono (TensorRep.ofTensor_restricts T)

end TensorClass
end Unification.OmegaNetworks.Circuit.Upper

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

noncomputable section

/-!
# Rank bounds and the concrete tensor order

Natural numbers in the quotient semiring are precisely the diagonal tensors.
These lemmas connect ordinary finite decompositions to the order used by states.
-/

open Unification.OmegaNetworks.Triples
open Unification.OmegaNetworks.Circuit.Upper.CoefficientTensor

namespace Unification.OmegaNetworks.Circuit.Upper.TensorClass

theorem ofTensor_zero {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] :
    ofTensor (0 : Tensor Coeff X Y Z) = 0 := by
  change ofTensor (0 : Tensor Coeff X Y Z) = ofTensor emptyTensor
  apply ofTensor_eq
  · refine ⟨fun x => x.elim, fun y => y.elim, fun z => z.elim, ?_⟩
    funext x
    exact x.elim
  · refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_⟩
    funext x y z
    simp [Tensor.restrict]

theorem natCast_eq_ofTensor_natTensor (n : ℕ) :
    (n : TensorClass) = ofTensor (natTensor n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, ofTensor_natTensor_zero]
    exact ofTensor_zero.symm
  | succ n ih =>
    rw [Nat.cast_succ, ih, ofTensor_natTensor_add n 1, ← ofTensor_add,
      ofTensor_natTensor_one]
    rfl

theorem le_rank_natCast (A : TensorClass) : A ≤ (rank A : TensorClass) := by
  induction A using Quotient.inductionOn with | h a =>
    change ofRep a ≤ (rank (ofRep a) : TensorClass)
    rw [← ofTensor_coeff a, rank_ofTensor, natCast_eq_ofTensor_natTensor]
    exact ofTensor_le ((rankAtMost_iff_natTensor_restricts _ _).mp
      (CoefficientTensor.rank_spec a.coeff))

theorem one_le_of_ne_zero {A : TensorClass} (hA : A ≠ 0) : 1 ≤ A := by
  induction A using Quotient.inductionOn with | h a =>
    change ofRep a ≠ 0 at hA
    change 1 ≤ ofRep a
    have ha : a.coeff ≠ 0 := by
      intro h
      apply hA
      rw [← ofTensor_coeff a, h, ofTensor_zero]
    rw [← ofTensor_coeff a]
    have h := ofTensor_le (nonzero_restricts_natTensor_one ha)
    rw [ofTensor_natTensor_one] at h
    exact h

theorem rank_eq_zero_iff (A : TensorClass) : rank A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hle := le_rank_natCast A
    rw [h, Nat.cast_zero] at hle
    exact le_antisymm hle (zero_le A)
  · rintro rfl
    change rank (ofTensor emptyTensor) = 0
    rw [rank_ofTensor, CoefficientTensor.rank_eq_zero_iff]
    funext x
    exact x.elim

@[simp] theorem Character.map_natCast (f : Character) (n : ℕ) : f n = n :=
  _root_.map_natCast f.toHom n

theorem Character.le_rank (f : Character) (A : TensorClass) : f A ≤ rank A := by
  have h := f.monotone' (le_rank_natCast A)
  simpa only [Character.map_natCast] using h

end Unification.OmegaNetworks.Circuit.Upper.TensorClass

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

noncomputable section

/-!
# Tensor powers and full repeated direct sums in the quotient

These bridges preserve the actual coefficient tensors used by interpolation.
-/

open scoped BigOperators NNReal
open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper.TensorClass

private def finSuccFunctions (n : ℕ) (X : Type*) :
    (Fin (n + 1) → X) ≃ X × (Fin n → X) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by
    rcases p with ⟨x, f⟩
    rfl

theorem ofTensor_power {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) (n : ℕ) :
    ofTensor (Tensor.power T n) = (ofTensor T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    change ofTensor (Tensor.power T 0) = ofTensor unitTensor
    have heq : Tensor.pullback (Equiv.ofUnique (Fin 0 → X) PUnit)
        (Equiv.ofUnique (Fin 0 → Y) PUnit) (Equiv.ofUnique (Fin 0 → Z) PUnit)
        unitTensor = Tensor.power T 0 := by
      funext x y z
      simp [Tensor.pullback, Tensor.power, unitTensor]
    rw [← heq]
    exact ofTensor_pullback_equiv _ _ _ _
  | succ n ih =>
    rw [pow_succ', ← ih, ofTensor_mul]
    have heq : Tensor.pullback (finSuccFunctions n X) (finSuccFunctions n Y)
        (finSuccFunctions n Z) (Tensor.product T (Tensor.power T n)) =
        Tensor.power T (n + 1) := by
      funext x y z
      simp [Tensor.pullback, Tensor.product, Tensor.power, finSuccFunctions,
        Fin.prod_univ_succ]
    rw [← heq]
    exact ofTensor_pullback_equiv _ _ _ _

theorem ofTensor_directSum_const {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) (n : ℕ) :
    ofTensor (Tensor.directSum (fun _ : Fin n => T)) =
      (n : TensorClass) * ofTensor T := by
  rw [natCast_eq_ofTensor_natTensor, ofTensor_mul]
  congr 1
  funext x y z
  simp only [Tensor.directSum, Tensor.product, CoefficientTensor.natTensor]
  split_ifs <;> simp

theorem Character.map_power_tensor (f : Character) {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor Coeff X Y Z) (n : ℕ) :
    f (ofTensor (Tensor.power T n)) = (f (ofTensor T)) ^ n := by
  rw [ofTensor_power]
  exact f.toHom.map_pow _ _

theorem Character.map_directSum_const (f : Character) {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor Coeff X Y Z) (n : ℕ) :
    f (ofTensor (Tensor.directSum (fun _ : Fin n => T))) =
      (n : ℝ≥0) * f (ofTensor T) := by
  rw [ofTensor_directSum_const, Character.map_mul, Character.map_natCast]

end Unification.OmegaNetworks.Circuit.Upper.TensorClass

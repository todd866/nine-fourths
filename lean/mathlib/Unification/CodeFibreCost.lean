import Mathlib.Logic.Relation
import Unification.CodeFibre

/-!
# What a second code on the fibre costs in robustness

A readout `obs : Ω → M` is robust against a change relation `adj` to the extent that
changes land inside a fibre and so leave the readout alone. Carrying a second
readout `g` on the same carrier spends that reserve: a change inside a fibre across
which `g` differs is no longer silent for the pair.

The content of this module is that the spending is exact, and that what can be
carried for free is a connectivity property. Write `FibreStep adj obs` for a change
that stays inside a fibre. Then:

* every change silent for the pair is silent for `obs` (`silent_of_jointSilent`), so
  a second code never buys robustness;
* a second code costs nothing exactly when it is constant along fibre-internal
  paths, that is, on the connected components of the fibres
  (`zeroCost_iff_constant_on_components`);
* on a fibre whose states are all joined by fibre-internal paths, any non-constant
  second code costs at least one silent change
  (`cost_of_nonconstant_on_connected_fibre`);
* the free codes are exactly the labellings of the components, so there are
  `|B|` to the power of the number of components of them and no more
  (`zeroCost_iff_factors_through_quot`, `zeroCostEquiv`): this is the capacity
  statement in its exact form;
* a second code that does cost exhibits a named change it has spent
  (`exists_spent_step_of_nonconstant`);
* using the fibre to the full, so that `obs` and `g` together separate every state,
  leaves no change silent at all (`no_jointSilent_of_jointly_injective`).

So the redundancy of a readout is one resource. It can be held as robustness or
spent on a second code, and the part available for free is fixed by how the change
relation already disconnects each fibre.

**THESIS.** Read `obs` as translation, `adj` as single-base substitution, and the
fibres as synonymy classes. Then the free capacity of a genetic code is the product
over amino acids of the number of connected components of their codon classes. For
the standard code every class is connected under single-base change except serine's,
which splits into `{AGU, AGC}` and `{UCU, UCC, UCA, UCG}`, so the free capacity is
exactly one bit and it lies at that boundary. The same holds of every genetic code
known to be used: across all 27 NCBI translation tables serine's class is
disconnected in 27, and the capacity is exactly one bit in 24. That arithmetic is a
finite computation over the code tables, not a theorem of this module; it is carried
out in `tools/conjectures/code_frontier.py`, and the reading of it is discussed in
`docs/CONJECTURES.md`, together with a first test of the reading against five
genomes (`tools/conjectures/fibre_signal.py`), whose result is mixed: the free
boundary carries more position-dependent structure than the paid boundaries of the
same amino acid in three eukaryotes and in neither bacterium. Nothing here says which codes any organism carries, and the
connectivity of codon families, with its evolutionary consequences, is studied
independently by Clayworth and Kornilov (doi 10.64898/2026.04.25.720843).
-/

namespace Unification.CodeFibre

variable {Ω M B : Type*}

/-- A change that stays inside a fibre of `obs`: silent for `obs` alone. -/
def FibreStep (adj : Ω → Ω → Prop) (obs : Ω → M) (w w' : Ω) : Prop :=
  adj w w' ∧ obs w = obs w'

/-- A change silent for the pair `(obs, g)`. -/
def JointSilent (adj : Ω → Ω → Prop) (obs : Ω → M) (g : Ω → B) (w w' : Ω) : Prop :=
  adj w w' ∧ obs w = obs w' ∧ g w = g w'

/-- `ZeroCost adj obs g`: the second code `g` removes no silent change. -/
def ZeroCost (adj : Ω → Ω → Prop) (obs : Ω → M) (g : Ω → B) : Prop :=
  ∀ w w', FibreStep adj obs w w' → g w = g w'

variable {adj : Ω → Ω → Prop} {obs : Ω → M} {g : Ω → B}

/-- A second code never buys robustness: whatever is silent for the pair was already
silent for the readout alone. -/
theorem silent_of_jointSilent {w w' : Ω} (h : JointSilent adj obs g w w') :
    FibreStep adj obs w w' :=
  ⟨h.1, h.2.1⟩

/-- A fibre-internal change across which the second code differs is silent for the
readout and not for the pair: this is one unit of robustness spent. -/
theorem not_jointSilent_of_ne {w w' : Ω} (hstep : FibreStep adj obs w w')
    (hg : g w ≠ g w') : FibreStep adj obs w w' ∧ ¬ JointSilent adj obs g w w' :=
  ⟨hstep, fun h => hg h.2.2⟩

/-- **The free capacity is a connectivity property.** A second code costs no
robustness exactly when it is constant along every chain of fibre-internal changes,
that is, exactly when it is constant on the connected components of the fibres. -/
theorem zeroCost_iff_constant_on_components :
    ZeroCost adj obs g ↔
      ∀ w w', Relation.ReflTransGen (FibreStep adj obs) w w' → g w = g w' := by
  constructor
  · intro h w w' hpath
    induction hpath with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (h _ _ hstep)
  · intro h w w' hstep
    exact h _ _ (Relation.ReflTransGen.single hstep)

/-- On a fibre whose states are all joined by fibre-internal changes, a second code
that is not constant costs at least one silent change. -/
theorem cost_of_nonconstant_on_connected_fibre {w w' : Ω}
    (hconn : Relation.ReflTransGen (FibreStep adj obs) w w') (hg : g w ≠ g w') :
    ¬ ZeroCost adj obs g := fun h =>
  hg (zeroCost_iff_constant_on_components.1 h _ _ hconn)

/-- **The free codes are exactly the labellings of the components.** `Quot` divides
by the equivalence closure of fibre-internal change, so its points are the connected
components of the fibres, and a second code is free exactly when it is pulled back
from them. Composed with `zeroCost_iff_constant_on_components` this also shows the
directed and undirected readings of "constant on components" agree here, with no
symmetry hypothesis on `adj`. -/
theorem zeroCost_iff_factors_through_quot :
    ZeroCost adj obs g ↔ ∃ h : Quot (FibreStep adj obs) → B, g = h ∘ Quot.mk _ := by
  constructor
  · intro hz
    exact ⟨Quot.lift g fun a b hab => hz a b hab, rfl⟩
  · rintro ⟨h, rfl⟩ w w' hstep
    exact congrArg h (Quot.sound hstep)

/-- **Capacity, exactly.** The free second codes with values in `B` correspond one
for one with the functions from the components to `B`. Counting both sides, a
readout carries exactly `|B|` to the power of the number of components of its fibres
worth of free side channel, which for the genetic code read with `B` two-valued is
the product over amino acids of their component counts. -/
def zeroCostEquiv :
    {g : Ω → B // ZeroCost adj obs g} ≃ (Quot (FibreStep adj obs) → B) where
  toFun g := Quot.lift g.1 fun a b hab => g.2 a b hab
  invFun h := ⟨h ∘ Quot.mk _, fun _ _ hstep => congrArg h (Quot.sound hstep)⟩
  left_inv _ := rfl
  right_inv _ := funext fun q => Quot.inductionOn q fun _ => rfl

/-- A second code that is not constant on a component does not merely fail to be
free: it names the change it has spent. -/
theorem exists_spent_step_of_nonconstant {w w' : Ω}
    (hconn : Relation.ReflTransGen (FibreStep adj obs) w w') (hg : g w ≠ g w') :
    ∃ u v, FibreStep adj obs u v ∧ g u ≠ g v := by
  by_contra hno
  push Not at hno
  exact hg (zeroCost_iff_constant_on_components.1 hno _ _ hconn)

/-- **Full use leaves nothing silent.** If the readout and the second code together
separate every pair of distinct states, then no change between distinct states is
silent for the pair. -/
theorem no_jointSilent_of_jointly_injective
    (hsep : ∀ w w', obs w = obs w' → g w = g w' → w = w') {w w' : Ω} (hne : w ≠ w') :
    ¬ JointSilent adj obs g w w' := fun h => hne (hsep _ _ h.2.1 h.2.2)

/-- A second code that factors through the readout costs nothing, since it cannot
vary inside a fibre. Together with `zeroCost_iff_constant_on_components` this places
the readout-measurable codes at the bottom of the scale: they are free because they
carry nothing new (`not_factors_of_shuffle_changes` is the other end). -/
theorem zeroCost_of_factors (h : Factors obs g) : ZeroCost adj obs g := by
  obtain ⟨k, rfl⟩ := h
  intro w w' hstep
  simp only [Function.comp_apply, hstep.2]

end Unification.CodeFibre

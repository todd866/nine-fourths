import Unification.StatAudit.Parity

/-!
# What order of sequence statistic a contact can hide from

Contact prediction from sequence reads an alignment, forms statistics of it, and
reports which residue pairs touch. Direct coupling analysis forms **pairwise**
statistics: the one- and two-site frequencies. Its working definition of a contact
is the graphical-model one -- two residues are coupled when fixing every other
residue leaves them dependent -- which this file writes as `Coupled`, in the
division-free form that the two-by-two table conditional on the rest has unequal
cross products.

The content here is that the order of the statistic, not the amount of sequence,
is what limits such a method.

* `uniform_uncoupled`: in the uniform ensemble no pair is coupled.
* `evenParity_coupled`: in the uniform ensemble on even-parity strings **every**
  pair is coupled.
* Those two ensembles agree on the marginal of every proper subset of residues
  (`Unification.StatAudit.evenParity_same_properMarginals`), so in particular on
  every one- and two-site frequency.
* `predictor_from_lowOrder_misses_every_contact`: a predictor reading only those
  statistics that reports no contact where there is none must report no contact
  where there is one, for every pair at once.
* `contacts_need_unbounded_order`: for each order `k` there is a chain long enough
  that a complete contact graph is invisible to every statistic of order `k`.

So completeness is not available to any bounded-order method. For a pairwise method
the failure has a usable direction: the ensembles it confuses carry *more* coupling
than it reports, never less, so what it loses are false negatives.

**THESIS.** A contact is a constraint among residues; a pair frequency is a cut of
the alignment at order two. The parity ensemble is the extreme case of a constraint
that lives above every cut below its own order, and it shows the gap is structural
rather than statistical: more sequence does not close it. Nothing here says that
proteins realise such ensembles, that real couplings are parity-like, or that any
particular missed contact has this cause. Those are empirical questions about how
much third-order connected covariation real alignments carry. `Basin.lean` records
the same shape one layer down, where an occupancy trace cannot see the conformation
moving underneath it.
-/

noncomputable section
namespace Unification.CellBio.Folding

open Unification.StatAudit Finset

/-- `Uncoupled μ i j`: fixing every residue other than `i` and `j`, the two-by-two
table of the remaining pair has equal cross products. For a positive table this is
conditional independence given the rest, which is the absence of an edge in a
graphical model and the sense in which coupling analysis calls a pair a contact.
Only distinct `i` and `j` describe a pair; on the diagonal the condition still
parses but says nothing about contact. -/
def Uncoupled {n : ℕ} (μ : BitDist n) (i j : Fin n) : Prop :=
  ∀ x : Fin n → Bool,
    μ.pmf x * μ.pmf (flipAt (flipAt x i) j) = μ.pmf (flipAt x i) * μ.pmf (flipAt x j)

/-- A pair is coupled when it is not uncoupled: a contact. -/
def Coupled {n : ℕ} (μ : BitDist n) (i j : Fin n) : Prop := ¬ Uncoupled μ i j

/-- In the uniform ensemble every two-by-two table is flat, so no pair is coupled
and a method that reports only what it can justify reports an empty contact graph. -/
theorem uniform_uncoupled (n : ℕ) (i j : Fin n) : Uncoupled (uniformDist n) i j := by
  intro _
  simp [uniformDist]

/-- **Every pair is a contact in the parity ensemble.** Flipping one of two residues
reverses the parity and flipping both restores it, so one diagonal of the two-by-two
table carries all of the mass and the other carries none. -/
theorem evenParity_coupled {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    Coupled (evenParityDist n hn) i j := by
  intro h
  set x : Fin n → Bool := fun _ => false with hxdef
  have hx : bitParity x = 0 := by simp [bitParity, hxdef]
  have hi : bitParity (flipAt x i) = 1 := by rw [bitParity_flipAt, hx, zero_add]
  have hj : bitParity (flipAt x j) = 1 := by rw [bitParity_flipAt, hx, zero_add]
  have hij : bitParity (flipAt (flipAt x i) j) = 0 := by
    rw [bitParity_flipAt, hi]
    decide
  have e0 : (evenParityDist n hn).pmf x = 2 / 2 ^ n := by simp [evenParityDist, hx]
  have eij : (evenParityDist n hn).pmf (flipAt (flipAt x i) j) = 2 / 2 ^ n := by
    simp [evenParityDist, hij]
  have ei : (evenParityDist n hn).pmf (flipAt x i) = 0 := by
    simp only [evenParityDist, hi]
    norm_num
  have ej : (evenParityDist n hn).pmf (flipAt x j) = 0 := by
    simp only [evenParityDist, hj]
    norm_num
  have hpos : (0 : ℝ) < 2 / 2 ^ n := by positivity
  have hcon := h x
  rw [e0, eij, ei, ej] at hcon
  nlinarith [hcon, hpos]

/-- **A low-order predictor that avoids false positives sees nothing at all.** The
statistics here are the marginals of every proper subset of residues, which include
every one- and two-site frequency and so everything available to pairwise coupling
analysis. A predictor that reports a contact only where the uniform ensemble has one
-- that is, never, since it has none -- reports no contact on the even-parity
ensemble either, because the statistics are identical; yet there every pair is a
contact. The misses are simultaneous: all `n (n - 1) / 2` of them. -/
theorem predictor_from_lowOrder_misses_every_contact {n : ℕ} (hn : 1 ≤ n)
    (predict : ({S : Finset (Fin n) // S ≠ univ} → (Fin n → Bool) → ℝ) →
      Fin n → Fin n → Prop)
    (sound : ∀ i j, predict (properMarginals (uniformDist n)) i j →
      Coupled (uniformDist n) i j)
    (i j : Fin n) :
    ¬ predict (properMarginals (evenParityDist n hn)) i j ∧
      Coupled (evenParityDist n hn) i j := by
  refine ⟨fun hp => ?_, evenParity_coupled hn i j⟩
  rw [← evenParity_same_properMarginals hn] at hp
  exact sound i j hp (uniform_uncoupled n i j)

/-- **No bounded order suffices.** For every order `k` there is a chain of residues
on which one ensemble has no contact, another has every contact, and the two agree
on the marginal of every residue set of size at most `k`. Pairwise coupling analysis
is the case `k = 2`. -/
theorem contacts_need_unbounded_order (k : ℕ) (hk : 1 ≤ k) :
    ∃ (n : ℕ) (hn : 1 ≤ n),
      k < n ∧
      (∀ S : Finset (Fin n), S.card ≤ k → ∀ a : Fin n → Bool,
        marginal (uniformDist n) S a = marginal (evenParityDist n hn) S a) ∧
      (∀ i j : Fin n, Uncoupled (uniformDist n) i j) ∧
      (∀ i j : Fin n, Coupled (evenParityDist n hn) i j) := by
  refine ⟨k + 1, by omega, by omega, ?_, uniform_uncoupled (k + 1), ?_⟩
  · intro S hS a
    have hne : S ≠ univ := by
      intro hSu
      rw [hSu, card_univ, Fintype.card_fin] at hS
      omega
    exact congrFun (congrFun (evenParity_same_properMarginals (n := k + 1) (by omega))
      ⟨S, hne⟩) a
  · exact evenParity_coupled (by omega)

end Unification.CellBio.Folding
end

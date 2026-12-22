import DimensionalUnification.Hangs.Making
import DimensionalUnification.Hangs.WholeCut

/-!
# A record is made when one prime mode comes into step with another

`Making` says how one state changes when a record is made. Here the state is that of all the prime modes, an amplitude over their
phases (`WholeRecord`). Both readings are of modes of that one state. Nothing else is there.

* `align`: mode `q` turns by as many steps as mode `p` reads. This is a making of a record in the sense of `Making`.
  `Record.sameStep_tells`: two modes at the same step hold a record.

Here `p` is read and `q` turns. In `Mutual` neither leads: each of the two shows the other.

**Not shown.** Why mode `q` turns with mode `p`, and when. That is given here, and it should come from `Alignment`. Also, this
kind of making should not be able to go on for ever. Every mode still to be used would have to stand on its first step at the start,
and each such mode leaves the amplitude at most half the room (`WholeRecord.share`). That is an argument and not a theorem here.
`Mutual.unending` does go on for ever, from the undisturbed whole.
-/

namespace DimensionalUnification.WholeMaking

open MeasureTheory Set
open DimensionalUnification.Whole DimensionalUnification.WholeRecord DimensionalUnification.Made
open scoped ENNReal

noncomputable section

/-- The states of the whole. -/
abbrev Amp := Lp ℂ 2 haar

/-! ## Reading one mode of the state -/

/-- The part of the state on a set of phases. -/
def part (s : Set State) (hs : MeasurableSet s) : Amp →ₗ[ℂ] Amp where
  toFun ψ := ((Lp.memLp ψ).indicator hs.nullMeasurableSet).toLp
  map_add' ψ χ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add ψ χ] with θ h
    by_cases hθ : θ ∈ s
    · simp only [Pi.add_apply, indicator_of_mem hθ]
      exact h
    · simp only [Pi.add_apply, indicator_of_notMem hθ, add_zero]
  map_smul' c ψ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c ψ] with θ h
    by_cases hθ : θ ∈ s
    · simp only [Pi.smul_apply, indicator_of_mem hθ]
      exact h
    · simp only [Pi.smul_apply, indicator_of_notMem hθ, smul_zero]

theorem part_ae (s : Set State) (hs : MeasurableSet s) (ψ : Amp) : part s hs ψ =ᵐ[haar] s.indicator ψ :=
  MemLp.coeFn_toLp ((Lp.memLp ψ).indicator hs.nullMeasurableSet)

variable {N : ℕ} [NeZero N]

/-- The phases at which mode `p` is on step `c`. -/
def on (p : Nat.Primes) (c : ZMod N) : Set State := {θ | step N (θ p) = c}

theorem measurableSet_on (p : Nat.Primes) (c : ZMod N) : MeasurableSet (on p c) :=
  (measurable_step.comp (measurable_pi_apply p)) (measurableSet_singleton c)

/-- **Mode `p` of the state, read to one of `N` steps of its turn.** -/
def mode (N : ℕ) [NeZero N] (p : Nat.Primes) : Reading Amp (ZMod N) where
  at_ c := part (on p c) (measurableSet_on p c)
  symm c ψ χ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [part_ae (on p c) (measurableSet_on p c) ψ, part_ae (on p c) (measurableSet_on p c) χ] with θ h1 h2
    rw [h1, h2]
    by_cases hθ : θ ∈ on p c <;> simp [hθ]
  same c ψ := Lp.ext <| by
    filter_upwards [part_ae (on p c) (measurableSet_on p c) ψ,
      part_ae (on p c) (measurableSet_on p c) (part (on p c) (measurableSet_on p c) ψ)] with θ h1 h2
    rw [h2, h1]
    by_cases hθ : θ ∈ on p c <;> simp [hθ, h1]
  other a b ψ hab := Lp.ext <| by
    filter_upwards [part_ae (on p b) (measurableSet_on p b) ψ,
      part_ae (on p a) (measurableSet_on p a) (part (on p b) (measurableSet_on p b) ψ), Lp.coeFn_zero ℂ 2 haar] with θ h1 h2 h3
    rw [h2, h3]
    by_cases hθ : θ ∈ on p a
    · have : θ ∉ on p b := fun hb => hab (hθ.symm.trans hb)
      simp [hθ, h1, this]
    · simp [hθ]
  all ψ := Lp.ext <| by
    have h : ∀ᵐ θ ∂haar, ∀ c : ZMod N, part (on p c) (measurableSet_on p c) ψ θ = (on p c).indicator ψ θ :=
      ae_all_iff.mpr fun c => part_ae _ _ ψ
    filter_upwards [h, Lp.coeFn_finsetSum Finset.univ fun c : ZMod N => part (on p c) (measurableSet_on p c) ψ] with θ h1 h2
    rw [h2, Finset.sum_apply, Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_eq_single (step N (θ p))]
    · exact indicator_of_mem (show θ ∈ on p (step N (θ p)) from rfl) _
    · exact fun c _ hc => indicator_of_notMem (fun h : step N (θ p) = c => hc h.symm) _
    · simp

/-! ## Two modes come into step -/

/-- Turn mode `q` by `c` steps, and no other mode. -/
def by_ (q : Nat.Primes) (c : ZMod N) : State := Pi.single q (turn c)

/-- The state with mode `q` turned by `c` steps. -/
def turned (q : Nat.Primes) (c : ZMod N) : Amp →ₗᵢ[ℂ] Amp :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun θ => -by_ q c + θ) (measurePreserving_add_left haar _)

omit [NeZero N] in
theorem turned_ae (q : Nat.Primes) (c : ZMod N) (ψ : Amp) : turned q c ψ =ᵐ[haar] fun θ => ψ (-by_ q c + θ) :=
  Lp.coeFn_compMeasurePreserving ψ (measurePreserving_add_left haar _)

omit [NeZero N] in
theorem turned_part (q : Nat.Primes) (c : ZMod N) {s : Set State} (hs : MeasurableSet s) (ψ : Amp) :
    ∀ᵐ θ ∂haar, turned q c (part s hs ψ) θ = s.indicator ψ (-by_ q c + θ) := by
  filter_upwards [turned_ae q c (part s hs ψ),
    (measurePreserving_add_left haar (-by_ q c)).quasiMeasurePreserving.ae (part_ae s hs ψ)] with θ h1 h2
  rw [h1, h2]

theorem on_other {p q : Nat.Primes} (h : p ≠ q) (a c : ZMod N) (θ : State) : -by_ q c + θ ∈ on p a ↔ θ ∈ on p a := by
  simp [on, by_, Pi.single_eq_of_ne h]

theorem on_self (q : Nat.Primes) (c : ZMod N) (θ : State) : -by_ q c + θ ∈ on q (0 : ZMod N) ↔ θ ∈ on q c := by
  have h := step_turn c (-turn c + θ q)
  rw [add_neg_cancel_left] at h
  simp only [on, by_, mem_ofPred_eq, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same, h, add_eq_left]

/-- **Mode `q` turns by as many steps as mode `p` reads.** So `q` comes to show `p`. Both are modes of the one state. -/
def align (N : ℕ) [NeZero N] {p q : Nat.Primes} (h : p ≠ q) : Making Amp (ZMod N) where
  what := mode N p
  shown := mode N q
  blank := 0
  turn c := turned q c
  keeps a c ψ := Lp.ext <| by
    filter_upwards [part_ae (on p a) (measurableSet_on p a) (turned q c ψ), turned_part q c (measurableSet_on p a) ψ,
      turned_ae q c ψ] with θ h1 h2 h3
    change part (on p a) (measurableSet_on p a) (turned q c ψ) θ = turned q c (part (on p a) (measurableSet_on p a) ψ) θ
    rw [h1, h2]
    by_cases hθ : θ ∈ on p a
    · rw [indicator_of_mem hθ, indicator_of_mem ((on_other h a c θ).mpr hθ), h3]
    · rw [indicator_of_notMem hθ, indicator_of_notMem (mt (on_other h a c θ).mp hθ)]
  apart a b ψ := Lp.ext <| by
    filter_upwards [part_ae (on p a) (measurableSet_on p a) (part (on q b) (measurableSet_on q b) ψ),
      part_ae (on q b) (measurableSet_on q b) (part (on p a) (measurableSet_on p a) ψ),
      part_ae (on p a) (measurableSet_on p a) ψ, part_ae (on q b) (measurableSet_on q b) ψ] with θ h1 h2 h3 h4
    change part (on p a) (measurableSet_on p a) (part (on q b) (measurableSet_on q b) ψ) θ =
      part (on q b) (measurableSet_on q b) (part (on p a) (measurableSet_on p a) ψ) θ
    rw [h1, h2]
    by_cases ha : θ ∈ on p a <;> by_cases hb : θ ∈ on q b <;> simp [ha, hb, h3, h4]
  shows c ψ hψ := by
    refine Lp.ext ?_
    replace hψ : part (on q (0 : ZMod N)) (measurableSet_on q 0) ψ = ψ := hψ
    filter_upwards [part_ae (on q c) (measurableSet_on q c) (turned q c ψ), turned_part q c (measurableSet_on q (0 : ZMod N)) ψ] with θ h1 h2
    change part (on q c) (measurableSet_on q c) (turned q c ψ) θ = turned q c ψ θ
    rw [hψ] at h2
    rw [h1]
    by_cases hθ : θ ∈ on q c
    · rw [indicator_of_mem hθ]
    · rw [indicator_of_notMem hθ, h2, indicator_of_notMem (mt (on_self q c θ).mp hθ)]

/-- The new amplitude is the old one, with mode `q` turned back by what mode `p` reads. -/
theorem align_apply {p q : Nat.Primes} (h : p ≠ q) (ψ : Amp) :
    (align N h).make ψ =ᵐ[haar] fun θ => ψ (-by_ q (step N (θ p)) + θ) := by
  have h1 : ∀ᵐ θ ∂haar, ∀ c : ZMod N, turned q c (part (on p c) (measurableSet_on p c) ψ) θ =
      (on p c).indicator ψ (-by_ q c + θ) := ae_all_iff.mpr fun c => turned_part q c _ ψ
  rw [Making.make_apply]
  filter_upwards [h1, Lp.coeFn_finsetSum Finset.univ fun c : ZMod N => turned q c (part (on p c) (measurableSet_on p c) ψ)]
    with θ h1 h2
  refine h2.trans ?_
  rw [Finset.sum_apply, Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_eq_single (step N (θ p))]
  · exact indicator_of_mem ((on_other h _ _ θ).mpr rfl) _
  · exact fun c _ hc => indicator_of_notMem (fun hm => hc ((on_other h c c θ).mp hm).symm) _
  · simp

end

end DimensionalUnification.WholeMaking

#print axioms DimensionalUnification.WholeMaking.align
#print axioms DimensionalUnification.WholeMaking.align_apply

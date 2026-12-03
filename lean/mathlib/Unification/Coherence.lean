import Unification.SteadyRegistrar
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Coherence and finite interior capacity

Biosystems paper 119 describes a maintained condition that survives because other
parts moved. Here the code reads the shadow `A` of a state in `A × B`. A cohering
step returns the shadow to its tolerance-class representative while preserving the
distinctions between inputs in the interior `B`. Interior change can thus be silent
to the shadow, as in the distinction between change and records in Metatime.

* Restore: erases distinctions in a nontrivial class and pays per step.
* Fall apart (carry forward): no Landauer erasure charge, but unstable as a record.
* Cohere: sustained at ongoing free-energy cost (`FlowModel`), with zero Landauer erasure
  charge (`coherence_no_erasure`) up to interior capacity, after which it pays or compresses.

Coherence costs a sustaining flow: maintaining a connected interior against relaxation requires
positive free-energy throughput (`FlowModel`). Under that sustaining flow, connected configurations
of many weakly connected parts vastly outnumber separated ones, making coherence the
path of least resistance. That physical premise motivates the flow field below.
The counting theorems concern the distinguishable states of a finite interior.
-/

namespace Unification.Coherence

open Landauer

variable {A B C S : Type*}

/-- A tolerance partition with a chosen representative belonging to each class.
This mirrors the definition in the separate restoring branch. -/
structure TolerancePartition (S C : Type*) where
  classOf : S → C
  representative : C → S
  classOf_representative : ∀ c, classOf (representative c) = c

/-- Restore the entire state to the representative of its own class. -/
def IsRestoring (P : TolerancePartition S C) (step : S → S) : Prop :=
  ∀ s, step s = P.representative (P.classOf s)

/-- Carry forward all distinctions between inputs. -/
def IsCarryForward (step : S → S) : Prop := Function.Injective step

/-- The representative condition on the shadow, with injectivity on the full state space. -/
def IsCohering (P : TolerancePartition A C) (step : A × B → A × B) : Prop :=
  IsCarryForward step ∧ ∀ s, (step s).1 = P.representative (P.classOf s.1)

/-- A perturbation can use any shadow value in this class. -/
abbrev ToleranceClass (P : TolerancePartition A C) (c : C) := {a : A // P.classOf a = c}

noncomputable instance [Fintype A] (P : TolerancePartition A C) (c : C) :
    Fintype (ToleranceClass P c) := Fintype.ofFinite _

/-- All states obtained by pairing a perturbation from class `c` with a used interior. -/
def usedStates (P : TolerancePartition A C) (c : C) (used : Set B) : Set (A × B) :=
  {s | P.classOf s.1 = c ∧ s.2 ∈ used}

/-- Coherence of a step on its possible inputs. A finite injective endomap is a
permutation, so a nontrivial class can collapse on a restricted set of inputs. -/
def IsCoheringOn (P : TolerancePartition A C) (step : A × B → A × B)
    (inputs : Set (A × B)) : Prop :=
  Set.InjOn step inputs ∧ ∀ s ∈ inputs, (step s).1 = P.representative (P.classOf s.1)

/-- Within interior capacity, a cohering endomap is a bijection on the finite state space, so
its entropy-drop Landauer erasure charge is zero for every input ensemble. Sustaining the
coherent interior itself still requires free-energy flow (`FlowModel`); only the bit-erasure
charge vanishes here. -/
theorem coherence_no_erasure [Fintype A] [Fintype B] {P : TolerancePartition A C}
    {step : A × B → A × B} (coheres : IsCohering P step) (bath : ThermalBath)
    (p : ProbDist (A × B)) :
    bath.kT * (shannonEntropy p - shannonEntropy
      (p.mapEquiv (Equiv.ofBijective step
        ⟨coheres.1, Finite.surjective_of_injective coheres.1⟩))) = 0 := by
  rw [shannonEntropy_mapEquiv, sub_self, mul_zero]

@[deprecated coherence_no_erasure (since := "2026-12-03")]
alias coherence_free := coherence_no_erasure

/-- Total coherence on a nonempty finite interior forces every shadow value to
be its class representative. Nontrivial absorption uses the reachable-input model. -/
theorem coherence_global_trivial [Fintype A] [Fintype B] [Nonempty B]
    {P : TolerancePartition A C} {step : A × B → A × B}
    (coheres : IsCohering P step) (a : A) : P.representative (P.classOf a) = a := by
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨s, hs⟩ := Finite.surjective_of_injective coheres.1 (a, b)
  have ha : a = P.representative (P.classOf s.1) := by
    simpa only [hs] using coheres.2 s
  have hc : P.classOf a = P.classOf s.1 := by
    rw [ha, P.classOf_representative]
  rw [hc, ← ha]

/-- A step that coheres on finitely many reachable inputs can be realized by a
permutation of the whole state space that agrees on those inputs. -/
theorem coherence_extends_to_permutation {P : TolerancePartition A C} {step : A × B → A × B}
    {inputs : Set (A × B)} [Finite inputs] (coheres : IsCoheringOn P step inputs) :
    ∃ perm : Equiv.Perm (A × B), ∀ s ∈ inputs, perm s = step s := by
  obtain ⟨perm, agrees⟩ := Equiv.Perm.exists_extending_pair
    (fun s : inputs => s.1) (fun s : inputs => step s.1) Subtype.val_injective
    (fun x y h => Subtype.ext (coheres.1 x.2 y.2 h))
  exact ⟨perm, fun s hs => agrees ⟨s, hs⟩⟩

/-- A restricted cohering step is a bijection from its input set to its image, so its
Landauer erasure charge vanishes on every ensemble of reachable inputs (distinct from
the positive free-energy throughput needed to sustain the coherent interior). -/
theorem coherence_no_erasure_on {P : TolerancePartition A C} {step : A × B → A × B}
    {inputs : Set (A × B)} [Fintype inputs]
    [Fintype (Set.range (fun s : inputs => step s.1))]
    (coheres : IsCoheringOn P step inputs) (bath : ThermalBath) (p : ProbDist inputs) :
    bath.kT * (shannonEntropy p - shannonEntropy
      (p.mapEquiv (Equiv.ofInjective (fun s : inputs => step s.1)
        (fun x y h => Subtype.ext (coheres.1 x.2 y.2 h))))) = 0 := by
  rw [shannonEntropy_mapEquiv, sub_self, mul_zero]

@[deprecated coherence_no_erasure_on (since := "2026-12-03")]
alias coherence_free_on := coherence_no_erasure_on

private theorem interior_injective {P : TolerancePartition A C} {c : C} {used : Set B}
    {step : A × B → A × B} (coheres : IsCoheringOn P step (usedStates P c used)) :
    Function.Injective (fun x : ToleranceClass P c × used => (step (x.1.1, x.2.1)).2) := by
  intro x y h
  have hx : (x.1.1, x.2.1) ∈ usedStates P c used := ⟨x.1.2, x.2.2⟩
  have hy : (y.1.1, y.2.1) ∈ usedStates P c used := ⟨y.1.2, y.2.2⟩
  have hxy := coheres.1 hx hy (Prod.ext (by rw [coheres.2 _ hx, coheres.2 _ hy, x.1.2, y.1.2]) h)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hxy)) (Subtype.ext (congrArg Prod.snd hxy))

/-- All combinations of a class of size `k` and the used interior must fit
inside the full interior after the shadow has returned to its representative. -/
theorem coherence_capacity [Fintype A] [Fintype B] {P : TolerancePartition A C}
    {c : C} {used : Finset B} {step : A × B → A × B}
    (coheres : IsCoheringOn P step (usedStates P c (used : Set B))) :
    Fintype.card (ToleranceClass P c) * used.card ≤ Fintype.card B := by
  simpa using Fintype.card_le_of_injective _ (interior_injective coheres)

/-- A length-`n` perturbation history, with the latest perturbation first. -/
abbrev History (K : Type*) (n : ℕ) := Fin n → K

/-- Run a step on a fresh perturbation and the interior left by the preceding history. -/
def historyInterior (step : A × B → A × B) (P : TolerancePartition A C) (c : C)
    (initial : B) : (n : ℕ) → History (ToleranceClass P c) n → B
  | 0, _ => initial
  | n + 1, h => (step ((h 0).1, historyInterior step P c initial n (Fin.tail h))).2

/-- If every new perturbation can occur with any reachable interior, local
coherence at each step preserves the complete history in the final interior. -/
theorem coherence_history_injective {P : TolerancePartition A C} {c : C} {initial : B}
    {step : A × B → A × B} {T : ℕ}
    (coheres : ∀ n < T, IsCoheringOn P step
      (usedStates P c (Set.range (historyInterior step P c initial n)))) :
    Function.Injective (historyInterior step P c initial T) := by
  induction T with
  | zero =>
    intro x y _
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    intro x y h
    let pack (z : History (ToleranceClass P c) (n + 1)) :
        ToleranceClass P c × Set.range (historyInterior step P c initial n) :=
      (z 0, ⟨historyInterior step P c initial n (Fin.tail z), ⟨Fin.tail z, rfl⟩⟩)
    have hp : pack x = pack y := interior_injective (coheres n (Nat.lt_succ_self n)) h
    have hhead := congrArg Prod.fst hp
    have htail := ih (fun m hm => coheres m (hm.trans (Nat.lt_succ_self n)))
      (congrArg (fun z => z.2.1) hp)
    exact (Fin.consEquiv fun _ => ToleranceClass P c).symm.injective (Prod.ext hhead htail)

/-- The final interior needs one distinct state for every length-`T` history. -/
theorem coherence_history_capacity [Fintype A] [Fintype B]
    {P : TolerancePartition A C} {c : C} {initial : B} {step : A × B → A × B} {T : ℕ}
    (coheres : ∀ n < T, IsCoheringOn P step
      (usedStates P c (Set.range (historyInterior step P c initial n)))) :
    Fintype.card (ToleranceClass P c) ^ T ≤ Fintype.card B := by
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ (coherence_history_injective coheres)

/-- With at least two perturbations to choose from, the erasure-free step count
is at most the base-`k` logarithm of interior capacity. -/
theorem coherence_steps_le_log [Fintype A] [Fintype B]
    {P : TolerancePartition A C} {c : C} {initial : B} {step : A × B → A × B} {T : ℕ}
    (coheres : ∀ n < T, IsCoheringOn P step
      (usedStates P c (Set.range (historyInterior step P c initial n))))
    (nontrivial : 1 < Fintype.card (ToleranceClass P c)) :
    (T : ℝ) ≤ Real.logb (Fintype.card (ToleranceClass P c) : ℝ) (Fintype.card B : ℝ) := by
  have hB : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨initial⟩
  apply (Real.le_logb_iff_rpow_le (by exact_mod_cast nontrivial) (Nat.cast_pos.mpr hB)).2
  rw [Real.rpow_natCast]
  exact_mod_cast coherence_history_capacity coheres

private theorem overflow_of_packing {H X O : Type*} [Fintype H] [Fintype O]
    {result : H → X} (pack : Set.range result → O) (injective : Function.Injective pack)
    (overflow : Fintype.card O < Fintype.card H) :
    ¬ Function.Injective result ∧
      Fintype.card H - Fintype.card O ≤ Fintype.card H - (Set.range result).ncard := by
  have hcard : (Set.range result).ncard ≤ Fintype.card O := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective pack injective
  refine ⟨?_, Nat.sub_le_sub_left hcard _⟩
  intro hinj
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card] at hcard
  exact overflow.not_ge hcard

/-- Beyond interior capacity, any map returning the shadow to a fixed
representative merges histories. The number of histories minus the number of
distinct outcomes is at least the excess over interior capacity. -/
theorem coherence_overflow [Fintype B] {K : Type*} [Fintype K] {T : ℕ}
    {result : History K T → A × B} {a : A}
    (fixed : ∀ h, (result h).1 = a) (overflow : Fintype.card B < Fintype.card K ^ T) :
    ¬ Function.Injective result ∧
      Fintype.card K ^ T - Fintype.card B ≤
        Fintype.card K ^ T - Set.ncard (Set.range result) := by
  have hfixed (x : Set.range result) : x.1.1 = a := by
    obtain ⟨h, hh⟩ := x.2
    exact (congrArg Prod.fst hh).symm.trans (fixed h)
  have hinj : Function.Injective (fun x : Set.range result => x.1.2) :=
    fun x y h => Subtype.ext (Prod.ext ((hfixed x).trans (hfixed y).symm) h)
  simpa [Fintype.card_fun] using
    overflow_of_packing _ hinj (by simpa [Fintype.card_fun] using overflow)

/-- If the shadow may finish anywhere in its class, it can retain distinctions
too. The overflow threshold then uses the whole class times the interior. -/
theorem tolerance_overflow [Fintype A] [Fintype B] {K : Type*} [Fintype K] {T : ℕ}
    {P : TolerancePartition A C} {c : C} {result : History K T → A × B}
    (stays : ∀ h, P.classOf (result h).1 = c)
    (overflow : Fintype.card (ToleranceClass P c) * Fintype.card B < Fintype.card K ^ T) :
    ¬ Function.Injective result ∧
      Fintype.card K ^ T - Fintype.card (ToleranceClass P c) * Fintype.card B ≤
        Fintype.card K ^ T - (Set.range result).ncard := by
  let pack (x : Set.range result) : ToleranceClass P c × B :=
    (⟨x.1.1, by
      obtain ⟨h, hh⟩ := x.2
      rw [← hh]
      exact stays h⟩, x.1.2)
  have hinj : Function.Injective pack :=
    fun _ _ h => Subtype.ext (congrArg (fun x : ToleranceClass P c × B => (x.1.1, x.2)) h)
  simpa [Fintype.card_fun] using
    overflow_of_packing pack hinj (by simpa [Fintype.card_fun] using overflow)

section Encoding

variable {H O : Type*} [Fintype H] [Fintype O] [Nonempty H] [DecidableEq H] [DecidableEq O]

/-- The output probabilities of a deterministic encoding of uniformly drawn histories. -/
noncomputable def outputDistribution (encode : H → O) : ProbDist O where
  prob o := ∑ h : H, if encode h = o then (Fintype.card H : ℝ)⁻¹ else 0
  nonneg o := Finset.sum_nonneg fun h _ => by split_ifs <;> positivity
  sum_eq_one := by
    rw [Finset.sum_comm]
    have hcard : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Thermal realization of a uniform history encoding. The initial output
register is blank. The final history register is reset and the remaining
information has the distribution induced by the encoding. -/
structure EncodingProcess (bath : ThermalBath) (encode : H → O) where
  blankHistory : H
  blankOutput : O
  process : ThermodynamicProcess (Ω := H × O) bath
  initial_eq : process.initial = ProbDist.uniform.prod (ProbDist.pointMass blankOutput)
  final_eq : process.final =
    (ProbDist.pointMass blankHistory).prod (outputDistribution encode)

/-- The Landauer lower bound equals `k_B T ln 2` times the Shannon bits erased. -/
theorem encoding_heat_ge {bath : ThermalBath} {encode : H → O}
    (run : EncodingProcess bath encode) :
    bath.kT * (Real.log (Fintype.card H : ℝ) - shannonEntropy (outputDistribution encode)) ≤
      run.process.heat := by
  simpa [run.initial_eq, run.final_eq, shannonEntropy_prod, shannonEntropy_pointMass,
    shannonEntropy_uniform] using heat_ge_of_second_law run.process

/-- Uniform input histories lose at least the log-cardinality excess over the
output register, which gives a positive Landauer heat bound at overflow.
Use the interior as output for representative coherence, or the class times
the interior if the shadow can vary within tolerance. -/
theorem overflow_heat {bath : ThermalBath} {encode : H → O}
    (run : EncodingProcess bath encode) (overflow : Fintype.card O < Fintype.card H) :
    0 < bath.kT * (Real.log (Fintype.card H : ℝ) - Real.log (Fintype.card O : ℝ)) ∧
      bath.kT * (Real.log (Fintype.card H : ℝ) - Real.log (Fintype.card O : ℝ)) ≤
        run.process.heat := by
  have hO : 0 < Fintype.card O := Fintype.card_pos_iff.mpr ⟨run.blankOutput⟩
  refine ⟨mul_pos bath.kT_pos (sub_pos.mpr
    (Real.log_lt_log (Nat.cast_pos.mpr hO) (by exact_mod_cast overflow))), ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (shannonEntropy_le_log_card _) _) bath.kT_pos.le).trans (encoding_heat_ge run)

end Encoding

/-- The heat bound for representative coherence is the history entropy in
excess of the interior's bit capacity, at the library's price per bit. -/
theorem coherence_overflow_heat {K : Type*} [Fintype K] [Fintype B] [Nonempty K]
    [DecidableEq K] [DecidableEq B] {T : ℕ} {bath : ThermalBath}
    {encode : History K T → B} (run : EncodingProcess bath encode)
    (overflow : Fintype.card B < Fintype.card K ^ T) :
    let charge := bath.kT * Real.log 2 *
      ((T : ℝ) * Real.logb 2 (Fintype.card K : ℝ) - Real.logb 2 (Fintype.card B : ℝ))
    0 < charge ∧ charge ≤ run.process.heat := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h := overflow_heat run (by simpa [Fintype.card_fun] using overflow)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h
  dsimp only
  convert h using 2 <;> unfold Real.logb <;> field_simp

/-- Learning a code of `bits` binary cells can clear the interior while
leaving a record. When the code is shorter than the history and retains
positive entropy, the Landauer lower bound lies between the charge for losing
all but `bits` bits and the strictly larger charge for erasing the whole history.
The recorded entropy determines the erased bit count. -/
theorem compress_cheaper {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    {T bits : ℕ} {bath : ThermalBath} {encode : History K T → (Fin bits → Bool)}
    (run : EncodingProcess bath encode)
    (shorterCode : (bits : ℝ) < (T : ℝ) * Real.logb 2 (Fintype.card K : ℝ))
    (retainsInformation : 0 < shannonEntropy (outputDistribution encode)) :
    let fullBits := (T : ℝ) * Real.logb 2 (Fintype.card K : ℝ)
    let erasedBits := fullBits - shannonEntropy (outputDistribution encode) / Real.log 2
    let price := bath.kT * Real.log 2
    0 < price * (fullBits - bits) ∧ price * (fullBits - bits) ≤ price * erasedBits ∧
      price * erasedBits < price * fullBits ∧ price * erasedBits ≤ run.process.heat := by
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have pricePos := mul_pos bath.kT_pos hlog
  have hrecord := shannonEntropy_le_log_card (outputDistribution encode)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Real.log_pow] at hrecord
  norm_num only [Nat.cast_ofNat] at hrecord
  dsimp only
  refine ⟨mul_pos pricePos (sub_pos.mpr shorterCode),
    mul_le_mul_of_nonneg_left
      (sub_le_sub_left ((div_le_iff₀ hlog).2 hrecord) _) pricePos.le,
    mul_lt_mul_of_pos_left (sub_lt_self _ (div_pos retainsInformation hlog)) pricePos, ?_⟩
  have hheat := encoding_heat_ge run
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at hheat
  convert hheat using 1
  unfold Real.logb
  field_simp

/-- Free-energy throughput sustaining weakly connected interior dimensions
against relaxation to equilibrium. Flow sustains the interior; the Landauer
charge concerns entropy erased in a thermal process. -/
structure FlowModel where
  flowNeeded : ℕ → ℝ
  flowNeeded_mono : Monotone flowNeeded

/-- The maximum sustainable dimension when the feasible set is nonempty and bounded. -/
noncomputable def FlowModel.sustainableDimension (model : FlowModel) (F : ℝ) : ℕ :=
  sSup {d | model.flowNeeded d ≤ F}

/-- The supremum is attained at every feasible flow with bounded dimension. -/
theorem FlowModel.sustainableDimension_spec (model : FlowModel) {F : ℝ}
    (feasible : model.flowNeeded 0 ≤ F) (bounded : BddAbove {d | model.flowNeeded d ≤ F}) :
    IsGreatest {d | model.flowNeeded d ≤ F} (model.sustainableDimension F) := by
  obtain ⟨n, hn⟩ := bounded
  have finite : {d | model.flowNeeded d ≤ F}.Finite :=
    (Set.finite_le_nat n).subset fun _ hd => hn hd
  exact (show {d | model.flowNeeded d ≤ F}.Nonempty from ⟨0, feasible⟩).isGreatest_csSup finite

/-- Every dimension up to the sustainable maximum is itself sustainable. -/
theorem FlowModel.sustainable_iff_le (model : FlowModel) {F : ℝ} {d : ℕ}
    (feasible : model.flowNeeded 0 ≤ F) (bounded : BddAbove {d | model.flowNeeded d ≤ F}) :
    model.flowNeeded d ≤ F ↔ d ≤ model.sustainableDimension F := by
  have greatest := model.sustainableDimension_spec feasible bounded
  exact ⟨fun hd => greatest.2 hd, fun hd => (model.flowNeeded_mono hd).trans greatest.1⟩

/-- Raising available flow expands the feasible set and weakly increases its maximum. -/
theorem FlowModel.sustainableDimension_mono (model : FlowModel) {F G : ℝ} (more : F ≤ G)
    (feasible : model.flowNeeded 0 ≤ F) (bounded : BddAbove {d | model.flowNeeded d ≤ G}) :
    model.sustainableDimension F ≤ model.sustainableDimension G := by
  exact csSup_le_csSup bounded ⟨0, feasible⟩ fun _ hd => hd.trans more

/-- In a finite model with one coordinate per interior dimension, the
number of distinguishable interior states is nondecreasing in sustainable dimension. -/
theorem FlowModel.sustainableCapacity_mono (model : FlowModel) (Cell : Type*)
    [Fintype Cell] [Nonempty Cell] {F G : ℝ} (more : F ≤ G)
    (feasible : model.flowNeeded 0 ≤ F) (bounded : BddAbove {d | model.flowNeeded d ≤ G}) :
    Fintype.card (Fin (model.sustainableDimension F) → Cell) ≤
      Fintype.card (Fin (model.sustainableDimension G) → Cell) := by
  simpa [Fintype.card_fun] using
    Nat.pow_le_pow_right (Fintype.card_pos (α := Cell))
      (model.sustainableDimension_mono more feasible bounded)

/-- The logarithmic erasure-free step bound also grows with available flow. -/
theorem FlowModel.sustainableStepBound_mono (model : FlowModel) (Cell : Type*)
    [Fintype Cell] [Nonempty Cell] {F G : ℝ} (more : F ≤ G)
    (feasible : model.flowNeeded 0 ≤ F) (bounded : BddAbove {d | model.flowNeeded d ≤ G})
    {k : ℕ} (nontrivial : 1 < k) :
    Real.logb (k : ℝ) (Fintype.card (Fin (model.sustainableDimension F) → Cell) : ℝ) ≤
      Real.logb (k : ℝ) (Fintype.card (Fin (model.sustainableDimension G) → Cell) : ℝ) := by
  exact Real.logb_le_logb_of_le (by exact_mod_cast nontrivial)
    (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_le.mpr (model.sustainableCapacity_mono Cell more feasible bounded))

end Unification.Coherence

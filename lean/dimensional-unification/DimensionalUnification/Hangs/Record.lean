import DimensionalUnification.Hangs.Levels

/-!
# A record: what it is, how it is made, and why it lasts

Everything here is one state of the whole of all the prime modes. Some modes `p` are read. Other modes `q` hold what is read. Nothing
outside the whole takes part.

**What it is.** Call a set of phases `W` *telling* if no two steps of the modes `p` can both be in it, with all else the same (`Tells`).
* `view_near`: **the one theorem.** If at most the weight `ε` of the state is outside a telling set, every entry of the view of `p` is within
  `2 √ε` of the record: the Born weights, and no interference. `record`: with nothing outside, the view is the record.
* `window_tells`: holders whose phases are within one step of the phases of the modes they hold, up to a fixed turn, are telling. So a
  record is an alignment. `sameStep_tells`: so are holders that stand at the same step.
* `history_keeps`: the whole's own history keeps every alignment. Only the fixed turn drifts.

**How it is made.** Each holder turns by the phase of the mode that it reads (`cwrite`). No jump is needed.
* `measurePreserving_cwrite`, `cwriteEquiv`: this can be undone, and it keeps the whole's measure.
* `made`: from ready holders it makes the record. `one_record`: the entropy of the view goes from `0` to `d log N`.
* `nothing_written`: a holder must be made ready. If turning the holders does not change the state, nothing is written.
* `history_makes_none`: the whole's own history makes no record. From ready holders, every view it leads to still has no entropy.
* `quantum_cwrite`: in levels, each quantum of the holder `q` becomes one of the mode `p q`, and `cwrite_add` says that the history after
  the turn is a free history. So the turn is a relabelling, and one state has a record or none depending on whether the holder is counted
  as `q` or as `p q`. `ForwardOnly` says which count is right.

**Why it lasts.** Undoing it takes every holder.
* `lasts`: whatever reversible change is made to all the other modes, a view without the holders is a sum with one term for each reading of
  the holders. The terms do not interfere, and their weights stay what the holders had. `holders_hold`: at the same step, those are the
  weights of the record.
* `mem_reach`, `reach_of_level`: with the energy `E` one can touch only the primes up to `e^E`. `lasts_beyond`: so holders above that keep
  the record against everything done with less, and the infinite whole always has them (`holders_beyond`). A finite whole could be
  reached in full.

This is von Neumann's account of measurement (1932), and Zurek's of why records are firm, inside the one whole.

**What is taken.** That a mode is touched only by whoever can pay for one quantum of it. **Not shown.** What makes the holders turn,
and when; and that a given record comes to be held out of reach.
-/

namespace DimensionalUnification.Record

open MeasureTheory Matrix Function
open DimensionalUnification.Whole DimensionalUnification.S0 DimensionalUnification.WholeRecord DimensionalUnification.WholeCut
open scoped ComplexConjugate ComplexOrder

noncomputable section

variable {d e N : ℕ} [NeZero N] {p q : Fin d → Nat.Primes} {v : Fin e → Nat.Primes} {ψ : State → ℂ}

theorem shift_other (hv : ∀ X Y, v X ≠ q Y) (a : Fin e → ZMod N) (Y : Fin d) : shift N v a (q Y) = 0 :=
  extend_apply' _ _ _ fun ⟨X, h⟩ => hv X Y h

theorem read_other (hv : ∀ X Y, v X ≠ q Y) (a : Fin e → ZMod N) (θ : State) : read N q (shift N v a + θ) = read N q θ :=
  funext fun Y => by simp only [WholeRecord.read, Pi.add_apply, shift_other hv, zero_add]

theorem integrable_normSq (h : MemLp ψ 2 haar) : Integrable (fun θ => Complex.normSq (ψ θ)) haar := by
  simp_rw [Complex.normSq_eq_norm_sq]
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

/-! ## What it is -/

/-- **A set of phases that tells the steps of the modes `p` apart.** -/
def Tells (N : ℕ) [NeZero N] (p : Fin d → Nat.Primes) (W : Set State) : Prop :=
  ∀ θ a b, shift N p a + θ ∈ W → shift N p b + θ ∈ W → a = b

/-- Where the holders `q` are aligned with the modes `p`: within one step, up to the fixed turns `s`. -/
def window (N : ℕ) [NeZero N] (p q : Fin d → Nat.Primes) (s : Fin d → ModePhase) : Set State :=
  {θ | ∀ X, step N (θ (q X) - θ (p X) - s X) = 0}

theorem window_tells (hp : Injective p) (hpq : ∀ X Y, p X ≠ q Y) (s : Fin d → ModePhase) : Tells N p (window N p q s) := fun θ a b ha hb => by
  have e : ∀ c, shift N p c + θ ∈ window N p q s → ∀ X, step N (θ (q X) - θ (p X) - s X) = c X := fun c hc X => by
    have h0 := hc X
    have hp0 : shift N p c (p X) = turn (c X) := hp.extend_apply _ _ _
    rw [Pi.add_apply, Pi.add_apply, shift_other hpq, hp0] at h0
    have h2 := step_turn (c X) (0 + θ (q X) - (turn (c X) + θ (p X)) - s X)
    rw [h0, add_zero] at h2
    rw [← h2]
    congr 1
    abel
  exact funext fun X => (e a ha X).symm.trans (e b hb X)

theorem measurableSet_window (p q : Fin d → Nat.Primes) (s : Fin d → ModePhase) : MeasurableSet (window N p q s) := by
  rw [window, Set.ofPred_forall]
  refine MeasurableSet.iInter fun X => ?_
  have hm : Measurable fun θ : State => θ (q X) - θ (p X) - s X :=
    (continuous_apply (q X) |>.sub (continuous_apply (p X)) |>.sub continuous_const).measurable
  exact (measurable_step.comp hm) (measurableSet_singleton 0)

/-- Where the holders stand at the same step as the modes they hold. -/
def sameStep (N : ℕ) [NeZero N] (p q : Fin d → Nat.Primes) : Set State := {θ | read N q θ = read N p θ}

theorem sameStep_tells (hp : Injective p) (hpq : ∀ X Y, p X ≠ q Y) : Tells N p (sameStep N p q) := fun θ a b ha hb => by
  simp only [sameStep, Set.mem_ofPred_eq, read_other hpq, read_shift hp] at ha hb
  exact add_right_cancel (ha.symm.trans hb)

/-- The weight of the state outside `W`. -/
def miss (W : Set State) (ψ : State → ℂ) : ℝ := ∫ θ in Wᶜ, Complex.normSq (ψ θ) ∂haar

/-- **THEOREM** (a record). With at most the weight `ε` outside a telling set, every entry of the view is within `2 √ε` of the record. -/
theorem view_near (hp : Injective p) {W : Set State} (mW : MeasurableSet W) (tells : Tells N p W) (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) {ε : ℝ} (out : miss W ψ ≤ ε) (a b : Fin d → ZMod N) :
    ‖view N p h a b - diagonal (fun c => (((weights N p ψ h1).prob c : ℝ) : ℂ)) a b‖ ≤ 2 * √ε := by
  by_cases hab : a = b
  · subst hab
    rw [diagonal_apply_eq, view_diag hp h h1, sub_self, norm_zero]
    positivity
  rw [diagonal_apply_ne _ hab, sub_zero]
  -- it is enough to do it for every weight that is a little larger
  suffices key : ∀ δ, 0 < δ → miss W ψ ≤ δ → ‖view N p h a b‖ ≤ 2 * √δ by
    by_contra! hlt
    have h0 : 0 ≤ ε := (setIntegral_nonneg mW.compl fun θ _ => Complex.normSq_nonneg _).trans out
    have h2 : √ε < ‖view N p h a b‖ / 2 := by linarith
    obtain ⟨t, h3, h4⟩ := exists_between h2
    have ht : 0 < t := (Real.sqrt_nonneg ε).trans_lt h3
    have := key (t ^ 2) (by positivity) (out.trans ((Real.sqrt_le_left ht.le).1 h3.le))
    rw [Real.sqrt_sq ht.le] at this
    linarith
  intro δ hδ out
  set n : State → ℝ := fun θ => Complex.normSq (ψ θ)
  have hi : Integrable n haar := integrable_normSq h
  set o : State → ℝ := Wᶜ.indicator n
  have n0 : ∀ θ, 0 ≤ n θ := fun θ => Complex.normSq_nonneg _
  have o0 : ∀ θ, 0 ≤ o θ := fun θ => Set.indicator_nonneg (fun θ _ => n0 θ) θ
  have t0 : 0 < √δ := Real.sqrt_pos.2 hδ
  have move : ∀ (f : State → ℝ) (c : Fin d → ZMod N), ∫ θ, f (shift N p c + θ) ∂haar = ∫ θ, f θ ∂haar := fun f c =>
    integral_add_left_eq_self f _
  have im : ∀ {f : State → ℝ}, Integrable f haar → ∀ c : Fin d → ZMod N, Integrable (fun θ => f (shift N p c + θ)) haar :=
    fun hf c => hf.comp_add_left _
  -- what one pair of steps gives, if the first of them is outside `W`
  set g : (Fin d → ZMod N) → (Fin d → ZMod N) → State → ℝ := fun a b θ => o (shift N p a + θ) / √δ / 2 + √δ * n (shift N p b + θ) / 2
  have g0 : ∀ a b θ, 0 ≤ g a b θ := fun a b θ => by
    have := o0 (shift N p a + θ); have := n0 (shift N p b + θ)
    positivity
  have ig : ∀ a b, Integrable (g a b) haar := fun a b =>
    (((im (hi.indicator mW.compl) a).div_const _).div_const _).add (((im hi b).const_mul _).div_const _)
  have one : ∀ a b θ, shift N p a + θ ∉ W → ‖ψ (shift N p a + θ)‖ * ‖ψ (shift N p b + θ)‖ ≤ g a b θ := fun a b θ ha => by
    have e : o (shift N p a + θ) = ‖ψ (shift N p a + θ)‖ ^ 2 := (Set.indicator_of_mem ha _).trans (Complex.normSq_eq_norm_sq _)
    simp only [g, e, n, Complex.normSq_eq_norm_sq]
    set x := ‖ψ (shift N p a + θ)‖
    set y := ‖ψ (shift N p b + θ)‖
    have : x * y * √δ ≤ (x ^ 2 / √δ / 2 + √δ * y ^ 2 / 2) * √δ := by
      field_simp
      nlinarith [sq_nonneg (x - √δ * y)]
    exact le_of_mul_le_mul_right this t0
  have le : ∀ θ, ‖ψ (shift N p a + θ) * conj (ψ (shift N p b + θ))‖ ≤ g a b θ + g b a θ := fun θ => by
    rw [norm_mul, RCLike.norm_conj]
    by_cases ha : shift N p a + θ ∈ W
    · have hb : shift N p b + θ ∉ W := fun hb => hab (tells θ a b ha hb)
      rw [mul_comm]
      linarith [one b a θ hb, g0 a b θ]
    · linarith [one a b θ ha, g0 b a θ]
  have Ig : ∀ a b, ∫ θ, g a b θ ∂haar ≤ √δ := fun a b => by
    have e : ∫ θ, g a b θ ∂haar = (∫ θ, o θ ∂haar) / √δ / 2 + √δ / 2 := by
      change ∫ θ, (o (shift N p a + θ) / √δ / 2 + √δ * n (shift N p b + θ) / 2) ∂haar = _
      rw [integral_add (((im (hi.indicator mW.compl) a).div_const _).div_const _) (((im hi b).const_mul _).div_const _)]
      simp only [integral_div, integral_const_mul, move n]
      rw [move o, show ∫ θ, n θ ∂haar = 1 from h1, mul_one]
    have : (∫ θ, o θ ∂haar) / √δ ≤ √δ := by
      rw [div_le_iff₀ t0, Real.mul_self_sqrt hδ.le, integral_indicator mW.compl]
      exact out
    linarith
  rw [view_apply]
  calc _ ≤ ∫ θ in read N p ⁻¹' {0}, (g a b θ + g b a θ) ∂haar :=
        norm_integral_le_of_norm_le ((ig a b).add (ig b a)).integrableOn (.of_forall le)
    _ ≤ ∫ θ, (g a b θ + g b a θ) ∂haar :=
        setIntegral_le_integral ((ig a b).add (ig b a)) (.of_forall fun θ => add_nonneg (g0 a b θ) (g0 b a θ))
    _ ≤ _ := by rw [integral_add (ig a b) (ig b a)]; linarith [Ig a b, Ig b a]

theorem miss_zero {W : Set State} (al : ∀ θ, ψ θ ≠ 0 → θ ∈ W) : miss W ψ = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun θ hθ => by
    by_contra hne
    exact hθ (al θ fun h0 => hne (by rw [h0, map_zero]))

/-- **THEOREM** (the exact case). A state inside a telling set has the record as its view. -/
theorem record (hp : Injective p) {W : Set State} (mW : MeasurableSet W) (tells : Tells N p W) (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (al : ∀ θ, ψ θ ≠ 0 → θ ∈ W) :
    view N p h = diagonal fun c => (((weights N p ψ h1).prob c : ℝ) : ℂ) := by
  ext a b
  have := view_near hp mW tells h h1 (miss_zero al).le a b
  rw [Real.sqrt_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- **The history keeps an alignment.** Only the fixed turn drifts. -/
theorem history_keeps {s : Fin d → ModePhase} {t : ℝ} {θ : State} (h : -flow t + θ ∈ window N p q s) :
    θ ∈ window N p q fun X => s X + (flow t (q X) - flow t (p X)) := fun X => by
  rw [← h X]
  simp only [Pi.add_apply, Pi.neg_apply]
  congr 1
  abel

/-- The entropy of a view with no interference is that of its weights. -/
theorem entropy_diagonal {B : Type*} [Fintype B] [DecidableEq B] (P : ProbDist B) {ρ : Matrix B B ℂ} (h : ρ.IsHermitian)
    (e : ρ = diagonal fun i => ((P.prob i : ℝ) : ℂ)) : Cut.entropy h = shannonEntropy P := by
  have h1 := h.roots_charpoly_eq_eigenvalues
  have h2 : ρ.charpoly.roots = Multiset.map (fun i => ((P.prob i : ℝ) : ℂ)) Finset.univ.val := by
    rw [e, charpoly_diagonal, Polynomial.roots_prod _ _ (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp
  have h3 := congrArg (fun s : Multiset ℂ => (s.map fun z => z.re * Real.log z.re).sum) (h1.symm.trans h2)
  simp only [Multiset.map_map, comp_def, Complex.ofReal_re, Complex.coe_algebraMap] at h3
  rw [Cut.entropy, shannonEntropy]
  exact congrArg _ h3

/-! ## How it is made -/

/-- **Writing**: each holder `q X` turns by the phase of the mode `p X`. -/
def cwrite (p q : Fin d → Nat.Primes) (θ : State) : State := extend q (fun X => θ (p X)) 0 + θ

/-- And back. -/
def cunwrite (p q : Fin d → Nat.Primes) (θ : State) : State := -extend q (fun X => θ (p X)) 0 + θ

theorem cwrite_read (hpq : ∀ X Y, p X ≠ q Y) (θ : State) (X : Fin d) : cwrite p q θ (p X) = θ (p X) := by
  rw [cwrite, Pi.add_apply, extend_apply' _ _ _ fun ⟨Y, h⟩ => hpq X Y h.symm, Pi.zero_apply, zero_add]

theorem cunwrite_read (hpq : ∀ X Y, p X ≠ q Y) (θ : State) (X : Fin d) : cunwrite p q θ (p X) = θ (p X) := by
  rw [cunwrite, Pi.add_apply, Pi.neg_apply, extend_apply' _ _ _ fun ⟨Y, h⟩ => hpq X Y h.symm, Pi.zero_apply, neg_zero, zero_add]

theorem cwrite_add (a b : State) : cwrite p q (a + b) = cwrite p q a + cwrite p q b := by
  have : extend q (fun X => (a + b) (p X)) (0 : Nat.Primes → ModePhase) =
      extend q (fun X => a (p X)) 0 + extend q (fun X => b (p X)) 0 := by
    funext r
    simp only [extend_def, Pi.add_apply, Pi.zero_apply]
    split_ifs <;> simp
  rw [cwrite, cwrite, cwrite, this]
  abel

/-- **Writing as a continuous automorphism of the whole.** -/
def cwriteEquiv (hpq : ∀ X Y, p X ≠ q Y) : State ≃ₜ+ State where
  toFun := cwrite p q
  invFun := cunwrite p q
  left_inv θ := by rw [cunwrite, funext (cwrite_read hpq θ), cwrite, neg_add_cancel_left]
  right_inv θ := by rw [cwrite, funext (cunwrite_read hpq θ), cunwrite, add_neg_cancel_left]
  map_add' := cwrite_add
  continuous_toFun := (continuous_pi fun r => by
    simp only [extend_def, Pi.zero_apply]
    split_ifs <;> fun_prop : Continuous fun θ : State => extend q (fun X => θ (p X)) (0 : Nat.Primes → ModePhase)).add continuous_id
  continuous_invFun := (continuous_pi fun r => by
    simp only [extend_def, Pi.zero_apply]
    split_ifs <;> fun_prop : Continuous fun θ : State => extend q (fun X => θ (p X)) (0 : Nat.Primes → ModePhase)).neg.add continuous_id

/-- **THEOREM**. Writing keeps the whole's measure. -/
theorem measurePreserving_cwrite (hpq : ∀ X Y, p X ≠ q Y) : MeasurePreserving (cwrite p q) haar haar := by
  have := ContinuousAddEquiv.isAddHaarMeasure_map haar (cwriteEquiv hpq)
  exact ⟨(cwriteEquiv hpq).continuous.measurable,
    Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (haar.map (cwriteEquiv hpq)) haar⟩

/-- The level of one quantum of the mode `r` is its phase. -/
theorem level_prime (r : Nat.Primes) (θ : State) : Levels.level r θ = fourier 1 (θ r) := by
  have hs : Levels.primesOf r ⊆ {r} := fun x hx => by
    rw [Levels.mem_primesOf, r.2.primeFactors, Finset.mem_singleton] at hx
    exact Finset.mem_singleton.2 (Subtype.ext hx)
  rw [Levels.level_eq hs, Finset.prod_singleton, r.2.factorization_self, Nat.cast_one]

/-- **Each quantum of the holder becomes one of the composite mode.** -/
theorem quantum_cwrite (hq : Injective q) (X : Fin d) (θ : State) :
    Levels.level (q X) (cwrite p q θ) = Levels.level (p X * q X) θ := by
  rw [Levels.level_mul (p X).2.ne_zero (q X).2.ne_zero, level_prime, level_prime, level_prime, cwrite, Pi.add_apply,
    hq.extend_apply, Levels.fourier_add_point]

/-- **The whole's state after the record is made.** -/
def after (p q : Fin d → Nat.Primes) (ψ : State → ℂ) : State → ℂ := fun θ => ψ (cunwrite p q θ)

/-- Writing back, as a change that can be undone. -/
def turnBack (hpq : ∀ X Y, p X ≠ q Y) : State ≃ᵐ State := (cwriteEquiv hpq).toHomeomorph.symm.toMeasurableEquiv

theorem measurePreserving_turnBack (hpq : ∀ X Y, p X ≠ q Y) : MeasurePreserving (turnBack hpq) haar haar :=
  MeasurePreserving.symm (cwriteEquiv hpq).toHomeomorph.toMeasurableEquiv (measurePreserving_cwrite hpq)

theorem memLp_after (hpq : ∀ X Y, p X ≠ q Y) (h : MemLp ψ 2 haar) : MemLp (after p q ψ) 2 haar :=
  h.comp_measurePreserving (measurePreserving_turnBack hpq)

theorem after_unit (hpq : ∀ X Y, p X ≠ q Y) (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) :
    ∫ θ, Complex.normSq (after p q ψ θ) ∂haar = 1 :=
  ((measurePreserving_turnBack hpq).integral_comp (turnBack hpq).measurableEmbedding fun θ => Complex.normSq (ψ θ)).trans h1

/-- What modes hold does not change under a reversible change that leaves them alone. -/
theorem weight_kept (V : State ≃ᵐ State) (hV : MeasurePreserving V haar haar) (alone : ∀ θ X, V θ (q X) = θ (q X)) (c : Fin d → ZMod N) :
    ∫ θ in read N q ⁻¹' {c}, Complex.normSq (ψ (V θ)) ∂haar = ∫ θ in read N q ⁻¹' {c}, Complex.normSq (ψ θ) ∂haar := by
  have m := hV.setIntegral_preimage_emb V.measurableEmbedding (fun θ => Complex.normSq (ψ θ)) (read N q ⁻¹' {c})
  have hs : V ⁻¹' (read N q ⁻¹' {c}) = read N q ⁻¹' {c} := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, WholeRecord.read, alone]
  rwa [hs] at m

/-- What is read has not changed. -/
theorem weights_after (hpq : ∀ X Y, p X ≠ q Y) (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) :
    weights N p (after p q ψ) (after_unit hpq h1) = weights N p ψ h1 := by
  simp only [weights]
  congr 1
  exact funext (weight_kept (turnBack hpq) (measurePreserving_turnBack hpq) (cunwrite_read hpq))

/-- **The holders are ready**: the state has nothing where a holder is not at its first step. -/
def Ready (N : ℕ) [NeZero N] (q : Fin d → Nat.Primes) (ψ : State → ℂ) : Prop := ∀ θ, read N q θ ≠ 0 → ψ θ = 0

theorem after_aligned (hq : Injective q) (r : Ready N q ψ) (θ : State) (hθ : after p q ψ θ ≠ 0) : θ ∈ window N p q 0 := fun X => by
  have h1 := congrFun (by_contra fun hne => hθ (r _ hne) : read N q (cunwrite p q θ) = 0) X
  simp only [WholeRecord.read, cunwrite, Pi.add_apply, Pi.neg_apply, hq.extend_apply, Pi.zero_apply] at h1
  rw [← h1, Pi.zero_apply]
  congr 1
  abel

/-- **THEOREM** (a record is made). From ready holders the view of the modes that were read becomes the record. -/
theorem made (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (r : Ready N q ψ) :
    view N p (memLp_after hpq h) = diagonal fun c => (((weights N p ψ h1).prob c : ℝ) : ℂ) := by
  rw [record hp (measurableSet_window p q 0) (window_tells hp hpq 0) _ (after_unit hpq h1) (after_aligned hq r), weights_after hpq h1]

/-- **THEOREM** (a holder must be made ready). If turning the holders does not change the state, nothing is written. -/
theorem nothing_written (same : ∀ w θ, ψ (extend q w 0 + θ) = ψ θ) : after p q ψ = ψ :=
  funext fun θ => by rw [after, ← same (fun X => θ (p X)) (cunwrite p q θ), cunwrite, add_neg_cancel_left]

/-- The holders are ready, and every other mode is undisturbed. -/
def blank (N : ℕ) [NeZero N] (q : Fin d → Nat.Primes) : State → ℂ :=
  (read N q ⁻¹' {0}).indicator fun _ => ((√((N : ℝ) ^ d) : ℝ) : ℂ)

theorem blank_ready : Ready N q (blank N q) := fun _ h => Set.indicator_of_notMem h _

theorem memLp_blank : MemLp (blank N q) 2 haar := (memLp_const _).indicator (measurableSet_read q 0).nullMeasurableSet

theorem card_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))) _

theorem blank_mul (θ θ' : State) (h : read N q θ = read N q θ') :
    blank N q θ * conj (blank N q θ') = (read N q ⁻¹' {0}).indicator (fun _ => (((N : ℝ) ^ d : ℝ) : ℂ)) θ := by
  by_cases h0 : read N q θ = 0
  · rw [blank, Set.indicator_of_mem (by exact h0), Set.indicator_of_mem (by exact h.symm.trans h0), Set.indicator_of_mem (by exact h0),
      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt card_pos.le]
  · have h1 : θ ∉ read N q ⁻¹' {0} := h0
    rw [blank, Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, zero_mul]

theorem blank_unit (hq : Injective q) : ∫ θ, Complex.normSq (blank N q θ) ∂haar = 1 := by
  have hN := card_pos (N := N) (d := d)
  rw [← Complex.ofReal_inj, ← integral_complex_ofReal]
  simp only [← Complex.mul_conj, blank_mul _ _ rfl]
  rw [integral_indicator (measurableSet_read q 0), setIntegral_const, share hq, Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  field_simp

/-- With ready holders all the steps of the other modes interfere in full, as in the undisturbed whole. -/
theorem blank_view (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) :
    view N p (memLp_blank (N := N) (q := q)) = view N p (memLp_const (1 : ℂ)) := by
  have hN := card_pos (N := N) (d := d)
  have both : haar.real (read N p ⁻¹' {0} ∩ read N q ⁻¹' {0}) = 1 / (N : ℝ) ^ (d + d) := by
    rw [← share (Fin.append_injective_iff.2 ⟨hp, hq, hpq⟩) 0]
    congr 1
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, WholeRecord.read, Fin.forall_fin_add,
      Fin.append_left, Fin.append_right, Pi.zero_apply]
  ext a b
  rw [undisturbed_view hp, view_apply]
  simp only [fun θ => blank_mul (N := N) (q := q) (shift N p a + θ) (shift N p b + θ) (by rw [read_other hpq, read_other hpq])]
  have e : ∀ θ, (read N q ⁻¹' {0}).indicator (fun _ => (((N : ℝ) ^ d : ℝ) : ℂ)) (shift N p a + θ) =
      (read N q ⁻¹' {0}).indicator (fun _ => (((N : ℝ) ^ d : ℝ) : ℂ)) θ := fun θ => by
    simp only [Set.indicator, Set.mem_preimage, read_other hpq]
  simp only [e]
  rw [setIntegral_indicator (measurableSet_read q 0), setIntegral_const, both, Complex.real_smul, ← Complex.ofReal_mul, pow_add]
  congr 1
  field_simp

theorem entropy_congr {B : Type*} [Fintype B] [DecidableEq B] {ρ σ : Matrix B B ℂ} (e : ρ = σ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    Cut.entropy hρ = Cut.entropy hσ := by subst e; rfl

theorem blank_weights (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) :
    weights N p (blank N q) (blank_unit hq) = weights N p (fun _ => 1) (by simp) := by
  have w : ∀ P Q : ProbDist (Fin d → ZMod N), P.prob = Q.prob → P = Q := fun P Q h => by cases P; cases Q; congr
  refine w _ _ (funext fun c => Complex.ofReal_injective ?_)
  rw [← view_diag hp memLp_blank (blank_unit hq) c, blank_view hp hq hpq, view_diag hp _ (by simp) c]

/-- **THEOREM** (one record, from the start). Before it is made the view has no entropy. Afterwards it has `d log N`. -/
theorem one_record (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) :
    Cut.entropy (Cut.seen_posSemidef (wave N p (memLp_blank (N := N) (q := q)))).isHermitian = 0 ∧
      Cut.entropy (Cut.seen_posSemidef (wave N p (memLp_after hpq (memLp_blank (N := N) (q := q))))).isHermitian = d * Real.log N := by
  refine ⟨(entropy_congr (blank_view hp hq hpq) _ _).trans (view_holds_nothing hp).1, ?_⟩
  exact (entropy_diagonal _ _ (made hp hq hpq memLp_blank (blank_unit hq) blank_ready)).trans
    ((congrArg shannonEntropy (blank_weights hp hq hpq)).trans (view_holds_nothing hp).2)

/-- **THEOREM** (the history makes no record). From ready holders, let every mode turn by any fixed amount, as the whole's history does.
The view still has no entropy. -/
theorem history_makes_none (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (u : State)
    (h : MemLp (fun θ => blank N q (u + θ)) 2 haar) : Cut.entropy (Cut.seen_posSemidef (wave N p h)).isHermitian = 0 := by
  classical
  -- turning the modes that are read changes nothing, and the rest is not seen
  let u' : State := fun r => if ∃ X, p X = r then 0 else u r
  have e : (fun θ => blank N q (u + θ)) = fun θ => blank N q (u' + θ) := funext fun θ => by
    have : read N q (u + θ) = read N q (u' + θ) := funext fun Y => by
      have : u' (q Y) = u (q Y) := ite_eq_right fun ⟨X, h⟩ => hpq X Y h
      simp only [WholeRecord.read, Pi.add_apply, this]
    simp only [blank, Set.indicator, Set.mem_preimage, this]
  have h' : MemLp (fun θ => blank N q (u' + θ)) 2 haar := e ▸ h
  have hv : view N p h = view N p (memLp_blank (N := N) (q := q)) := by
    rw [← unseen_turn p memLp_blank u' (fun X => ite_eq_left ⟨X, rfl⟩) h']
    clear_value u'
    ext a b
    rw [view_apply, view_apply]
    simp only [fun θ => congrFun e θ]
  exact (entropy_congr hv _ (Cut.seen_posSemidef _).isHermitian).trans (one_record hp hq hpq).1

/-! ## Why it lasts -/

/-- At the same step, the holders have the weights of what they hold. -/
theorem holders_hold (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (al : ∀ θ, ψ θ ≠ 0 → θ ∈ sameStep N p q) :
    weights N q ψ h1 = weights N p ψ h1 := by
  simp only [weights]
  congr 1
  funext c
  rw [← integral_indicator (measurableSet_read q c), ← integral_indicator (measurableSet_read p c)]
  congr 1
  funext θ
  by_cases h0 : ψ θ = 0
  · simp [Set.indicator, h0]
  · simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, show read N q θ = read N p θ from al θ h0]

/-- The part of a state in which the modes `q` stand at `c`. -/
def term (N : ℕ) [NeZero N] (q : Fin d → Nat.Primes) (φ : State → ℂ) (c : Fin d → ZMod N) : State → ℂ :=
  (read N q ⁻¹' {c}).indicator φ

theorem memLp_term (h : MemLp ψ 2 haar) (c : Fin d → ZMod N) : MemLp (term N q ψ c) 2 haar :=
  h.indicator (measurableSet_read q c).nullMeasurableSet

/-- **THEOREM** (no interference through what is left out). A view without the modes `q` is the sum of what it would be for each
reading of `q`. -/
theorem view_mix (hv : ∀ X Y, v X ≠ q Y) (h : MemLp ψ 2 haar) :
    view N v h = ∑ c : Fin d → ZMod N, view N v (memLp_term (N := N) (q := q) h c) := by
  ext a b
  have hm : ∀ {φ : State → ℂ}, MemLp φ 2 haar → ∀ a, MemLp (fun θ => φ (shift N v a + θ)) 2 haar := fun h a =>
    h.comp_measurePreserving (measurePreserving_add_left haar (shift N v a))
  rw [Matrix.sum_apply]
  simp only [view_apply]
  have hi : ∀ c ∈ (Finset.univ : Finset (Fin d → ZMod N)), Integrable
      (fun θ => term N q ψ c (shift N v a + θ) * conj (term N q ψ c (shift N v b + θ))) (haar.restrict (read N v ⁻¹' {0})) :=
    fun c _ => ((hm (memLp_term h c) a).integrable_mul (hm (memLp_term h c) b).star).integrableOn
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  change _ = ∑ c, term N q ψ c (shift N v a + θ) * conj (term N q ψ c (shift N v b + θ))
  rw [Finset.sum_eq_single (read N q θ)]
  · have hr : ∀ a, shift N v a + θ ∈ read N q ⁻¹' {read N q θ} := fun a => read_other hv a θ
    rw [term, Set.indicator_of_mem (hr a), Set.indicator_of_mem (hr b)]
  · intro c _ hc
    have hr : shift N v a + θ ∉ read N q ⁻¹' {c} := fun h' => hc (h'.symm.trans (read_other hv a θ))
    rw [term, Set.indicator_of_notMem hr, zero_mul]
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- **THEOREM** (a record lasts while its holders are left alone). Let any reversible change `V` of the whole follow that does not touch
the holders `q`. Every view without `q` is a sum over the readings of `q`, with no interference between them, and with the weights that
the holders had. -/
theorem lasts (h : MemLp ψ 2 haar) (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (V : State ≃ᵐ State) (hV : MeasurePreserving V haar haar)
    (alone : ∀ θ X, V θ (q X) = θ (q X)) (hv : ∀ X Y, v X ≠ q Y) :
    view N v (h.comp_measurePreserving hV) = ∑ c : Fin d → ZMod N, view N v (memLp_term (N := N) (q := q) (h.comp_measurePreserving hV) c) ∧
      ∀ c, ∫ θ, Complex.normSq (term N q (ψ ∘ V) c θ) ∂haar = (weights N q ψ h1).prob c := by
  refine ⟨view_mix hv _, fun c => (Eq.trans ?_ (weight_kept V hV alone c) : _)⟩
  rw [← integral_indicator (measurableSet_read q c)]
  congr 1
  funext θ
  by_cases h : θ ∈ read N q ⁻¹' {c}
  · rw [term, Set.indicator_of_mem h, Set.indicator_of_mem h]; rfl
  · rw [term, Set.indicator_of_notMem h, Set.indicator_of_notMem h, map_zero]

/-- The modes with a quantum of energy at most `E`. -/
def reach (E : ℝ) : Finset Nat.Primes := (MostHeld.states E).subtype Nat.Prime

theorem mem_reach {E : ℝ} {p : Nat.Primes} : p ∈ reach E ↔ Real.log (p : ℕ) ≤ E := by
  have h : p ∈ reach E ↔ (p : ℕ) ∈ MostHeld.states E := Finset.mem_subtype
  rw [h, MostHeld.mem_states, and_iff_right p.2.pos]

/-- A level with energy at most `E` winds round no mode outside the reach of `E`. -/
theorem reach_of_level {E : ℝ} {n : ℕ} (hn : n ∈ MostHeld.states E) : Levels.primesOf n ⊆ reach E := fun p hp => by
  obtain ⟨hpos, hE⟩ := MostHeld.mem_states.1 hn
  rw [Levels.mem_primesOf] at hp
  exact mem_reach.2 ((Real.log_le_log (Nat.cast_pos.2 p.2.pos) (Nat.cast_le.2 (Nat.le_of_mem_primeFactors hp))).trans hE)

/-- **The whole always has holders beyond the reach of `E`.** -/
theorem holders_beyond (E : ℝ) (d : ℕ) : ∃ q : Fin d → Nat.Primes, Injective q ∧ ∀ X, E < Real.log (q X : ℕ) := by
  have : Infinite {x : Nat.Primes // x ∉ reach E} := ((reach E).finite_toSet.infinite_compl).to_subtype
  let f := Infinite.natEmbedding {x : Nat.Primes // x ∉ reach E}
  exact ⟨fun X => (f X).1, fun X Y h => Fin.val_injective (f.injective (Subtype.ext h)), fun X => not_le.1 fun hle => (f X).2 (mem_reach.2 hle)⟩

/-- **THEOREM** (a record beyond reach lasts). If each holder costs more than `E`, `lasts` holds for every reversible change made within
the reach of `E`. -/
theorem lasts_beyond {E : ℝ} (far : ∀ X, E < Real.log (q X : ℕ)) (h : MemLp ψ 2 haar) (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1)
    (V : State ≃ᵐ State) (hV : MeasurePreserving V haar haar) (within : ∀ θ m, m ∉ reach E → V θ m = θ m) (hv : ∀ X Y, v X ≠ q Y) :
    view N v (h.comp_measurePreserving hV) = ∑ c : Fin d → ZMod N, view N v (memLp_term (N := N) (q := q) (h.comp_measurePreserving hV) c) ∧
      ∀ c, ∫ θ, Complex.normSq (term N q (ψ ∘ V) c θ) ∂haar = (weights N q ψ h1).prob c :=
  lasts h h1 V hV (fun θ X => within θ _ fun hm => absurd (mem_reach.1 hm) (not_le.2 (far X))) hv

end

end DimensionalUnification.Record

#print axioms DimensionalUnification.Record.view_near
#print axioms DimensionalUnification.Record.record
#print axioms DimensionalUnification.Record.made
#print axioms DimensionalUnification.Record.one_record
#print axioms DimensionalUnification.Record.history_makes_none
#print axioms DimensionalUnification.Record.quantum_cwrite
#print axioms DimensionalUnification.Record.lasts
#print axioms DimensionalUnification.Record.lasts_beyond

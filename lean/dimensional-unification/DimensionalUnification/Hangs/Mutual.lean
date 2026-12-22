import DimensionalUnification.Hangs.WholeMaking
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Each mode records the other

In `WholeMaking` one mode is read and the other turns. Here neither leads. Two modes of the one state beat against each other: the
state is turned by a phase that depends on both their steps together, and on neither first (`make_both`).

* `both_symm`: exchange the two modes, and it is the same change of the same state.
* `each_shows`: so each mode comes to show the other. A mode shows by its **beat**, which is how the state answers when that mode is
  turned (`beat`), and not by its place.
* `undisturbed_blank`: undisturbed, the whole shows nothing at any mode.
* `unending`: start from the undisturbed whole, and let each mode beat with the next, for ever. Every record is new and says something.
  So the whole of the prime modes never comes back (`unending_never_returns`), in an order that needs no clock.

This is a bridge to the controlled phase of quantum information, which is symmetric in its two parties.

**Not shown.** That the modes do beat in this way, which ones, and when. The change is still put in by hand, one pair at a time, and it
is not `Whole.flow`. The state keeps every alternative, and nothing here says why one of them is met.
-/

namespace DimensionalUnification.Mutual

open MeasureTheory Set Finset
open DimensionalUnification.Whole DimensionalUnification.WholeRecord DimensionalUnification.Made DimensionalUnification.WholeMaking
open scoped ComplexConjugate

noncomputable section

variable {N : ℕ} [NeZero N] {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- The phase of `k` steps out of `N`. -/
abbrev χ (k : ZMod N) : ℂ := ZMod.stdAddChar k

theorem sum_χ (a : ZMod N) : ∑ k : ZMod N, χ (a * k) = if a = 0 then (N : ℂ) else 0 := by
  have h := AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar N)
  rw [ZMod.card] at h
  simp only [mul_comm a]
  refine h.trans ?_
  split_ifs <;> simp

/-! ## A mode read by its beat -/

/-- What a set of turns `T` is to be: turns that add. -/
structure Turns (T : ZMod N → 𝓗 →ₗᵢ[ℂ] 𝓗) : Prop where
  zero : ∀ x, T 0 x = x
  add : ∀ a b x, T a (T b x) = T (a + b) x

/-- The part of the state that answers a turn of `k` steps with the phase `-c k`. -/
def beatPart (T : ZMod N → 𝓗 →ₗᵢ[ℂ] 𝓗) (c : ZMod N) : 𝓗 →ₗ[ℂ] 𝓗 := (N : ℂ)⁻¹ • ∑ k, χ (c * k) • (T k).toLinearMap

theorem beatPart_apply (T : ZMod N → 𝓗 →ₗᵢ[ℂ] 𝓗) (c : ZMod N) (x : 𝓗) :
    beatPart T c x = (N : ℂ)⁻¹ • ∑ k, χ (c * k) • T k x := by simp [beatPart]

theorem N_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)

theorem turn_beatPart {T : ZMod N → 𝓗 →ₗᵢ[ℂ] 𝓗} (h : Turns T) (c k : ZMod N) (x : 𝓗) :
    T k (beatPart T c x) = χ (-(c * k)) • beatPart T c x := by
  rw [beatPart_apply, map_smul, map_sum, smul_comm]
  congr 1
  rw [smul_sum, ← Equiv.sum_comp (Equiv.addLeft k) fun j => χ (-(c * k)) • χ (c * j) • T j x]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, h.add, smul_smul, Equiv.coe_addLeft, χ, χ, χ, ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-- If every turn answers with the phase `-c k`, the state beats at `c` and at nothing else. -/
theorem beatPart_of {T : ZMod N → 𝓗 →ₗᵢ[ℂ] 𝓗} {c : ZMod N} {x : 𝓗} (h : ∀ k, T k x = χ (-(c * k)) • x) (b : ZMod N) :
    beatPart T b x = if b = c then x else 0 := by
  have e : ∀ k, χ (b * k) • T k x = χ ((b - c) * k) • x := fun k => by
    rw [h, smul_smul, χ, χ, χ, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [beatPart_apply, sum_congr rfl fun k _ => e k, ← sum_smul, sum_χ, smul_smul]
  by_cases hb : b = c
  · rw [ite_eq_left (sub_eq_zero.mpr hb), ite_eq_left hb, inv_mul_cancel₀ N_ne, one_smul]
  · rw [ite_eq_right (sub_ne_zero.mpr hb), ite_eq_right hb, mul_zero, zero_smul]

/-- **A mode read by its beat**: how the state answers when the mode is turned. -/
def beat {T : ZMod N → 𝓗 →ₗᵢ[ℂ] 𝓗} (h : Turns T) : Reading 𝓗 (ZMod N) where
  at_ := beatPart T
  symm c x y := by
    have hT : ∀ k, inner ℂ (T k x) y = inner ℂ x (T (-k) y) := fun k => by
      conv_lhs => rw [← h.zero y, ← add_neg_cancel k, ← h.add, (T k).inner_map_map]
    have hN : conj ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by rw [map_inv₀, Complex.conj_natCast]
    rw [beatPart_apply, beatPart_apply, inner_smul_left, inner_smul_right, hN, sum_inner, inner_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.neg (ZMod N)) fun k => inner ℂ x (χ (c * k) • T k y)]
    refine sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, inner_smul_right, hT, Equiv.neg_apply, mul_neg, χ, χ, AddChar.map_neg_eq_conj]
  same c x := by rw [beatPart_of fun k => turn_beatPart h c k x, ite_eq_left rfl]
  other b c x hbc := by rw [beatPart_of fun k => turn_beatPart h c k x, ite_eq_right hbc]
  all x := by
    simp only [beatPart_apply]
    rw [← smul_sum, sum_comm]
    simp only [← sum_smul]
    rw [sum_congr rfl fun k _ => by rw [sum_congr rfl fun c _ => by rw [mul_comm c k], sum_χ], sum_eq_single 0]
    · rw [ite_eq_left rfl, h.zero, smul_smul, inv_mul_cancel₀ N_ne, one_smul]
    · exact fun k _ hk => by rw [ite_eq_right hk, zero_smul]
    · simp

/-! ## Turned by a phase -/

theorem norm_sq_parts (R : Reading 𝓗 (ZMod N)) (x : 𝓗) : ‖x‖ ^ 2 = ∑ s, ‖R.at_ s x‖ ^ 2 := by
  have : (inner ℂ x x : ℂ) = ∑ s, inner ℂ (R.at_ s x) (R.at_ s x) := by
    conv_lhs => rw [← R.all x, inner_sum]
    exact sum_congr rfl fun s _ => by rw [R.all, R.symm, R.same]
  simp only [inner_self_eq_norm_sq_to_K] at this
  exact_mod_cast this

/-- Each part of the state, turned by a phase of `c` times what is read there. -/
def tiltMap (R : Reading 𝓗 (ZMod N)) (c : ZMod N) : 𝓗 →ₗ[ℂ] 𝓗 := ∑ s, χ (c * s) • R.at_ s

theorem tiltMap_apply (R : Reading 𝓗 (ZMod N)) (c : ZMod N) (x : 𝓗) : tiltMap R c x = ∑ s, χ (c * s) • R.at_ s x := by simp [tiltMap]

theorem part_tilt (R : Reading 𝓗 (ZMod N)) (c s : ZMod N) (x : 𝓗) : R.at_ s (tiltMap R c x) = χ (c * s) • R.at_ s x := by
  rw [tiltMap_apply, map_sum, sum_eq_single s]
  · rw [map_smul, R.same]
  · exact fun r _ hr => by rw [map_smul, R.other s r x hr.symm, smul_zero]
  · simp

def tilt (R : Reading 𝓗 (ZMod N)) (c : ZMod N) : 𝓗 →ₗᵢ[ℂ] 𝓗 where
  toLinearMap := tiltMap R c
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_parts R, norm_sq_parts R x]
    exact sum_congr rfl fun s _ => by rw [part_tilt, norm_smul, χ, AddChar.norm_apply, one_mul]

theorem tilt_apply (R : Reading 𝓗 (ZMod N)) (c : ZMod N) (x : 𝓗) : tilt R c x = ∑ s, χ (c * s) • R.at_ s x := tiltMap_apply R c x

/-- What leaves the readings alone leaves the tilt alone. -/
theorem tilt_comm {R : Reading 𝓗 (ZMod N)} {f : 𝓗 →ₗ[ℂ] 𝓗} (h : ∀ s x, f (R.at_ s x) = R.at_ s (f x)) (c : ZMod N) (x : 𝓗) :
    f (tilt R c x) = tilt R c (f x) := by
  rw [tilt_apply, tilt_apply, map_sum]
  exact sum_congr rfl fun s _ => by rw [map_smul, h]

/-- A turn of the mode, seen through the tilt. -/
theorem turn_tilt {R : Reading 𝓗 (ZMod N)} {T : ZMod N → 𝓗 →ₗᵢ[ℂ] 𝓗} (h : ∀ s k x, T k (R.at_ s x) = R.at_ (k + s) (T k x))
    (c k : ZMod N) (x : 𝓗) : T k (tilt R c x) = χ (-(c * k)) • tilt R c (T k x) := by
  rw [tilt_apply, tilt_apply, map_sum, smul_sum,
    ← Equiv.sum_comp (Equiv.addLeft k) fun s => χ (-(c * k)) • χ (c * s) • R.at_ s (T k x)]
  refine sum_congr rfl fun s _ => ?_
  rw [map_smul, h, smul_smul, Equiv.coe_addLeft, χ, χ, χ, ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-! ## Two prime modes -/

theorem turn_add (a b : ZMod N) : turn (a + b) = turn a + turn b := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [← sub_eq_zero, turn, turn, turn, ← AddCircle.coe_add, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((a + b).val : ℝ) = a.val + b.val - N * m := ⟨(a.val + b.val) / N, by
    rw [ZMod.val_add, eq_sub_iff_add_eq]
    exact_mod_cast Nat.mod_add_div (a.val + b.val) N⟩
  refine ⟨-(m : ℤ), ?_⟩
  rw [hm, zsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem by_add (q : Nat.Primes) (a b : ZMod N) : by_ q (a + b) = by_ q a + by_ q b := by
  rw [by_, by_, by_, turn_add, Pi.single_add]

theorem turned_turns (q : Nat.Primes) : Turns (turned (N := N) q) where
  zero ψ := Lp.ext <| by
    filter_upwards [turned_ae q (0 : ZMod N) ψ] with θ h
    have : by_ q (0 : ZMod N) = 0 := by simp [by_, turn]
    rw [h, this, neg_zero, zero_add]
  add a b ψ := Lp.ext <| by
    filter_upwards [turned_ae q a (turned q b ψ), turned_ae q (a + b) ψ,
      (measurePreserving_add_left haar (-by_ q a)).quasiMeasurePreserving.ae (turned_ae q b ψ)] with θ h1 h2 h3
    rw [h1, h2, h3, by_add, neg_add_rev, add_assoc]

theorem turned_mode (q : Nat.Primes) (s k : ZMod N) (ψ : Amp) :
    turned q k ((mode N q).at_ s ψ) = (mode N q).at_ (k + s) (turned q k ψ) := Lp.ext <| by
  filter_upwards [turned_part q k (measurableSet_on q s) ψ, turned_ae q k ψ,
    part_ae (on q (k + s)) (measurableSet_on q (k + s)) (turned q k ψ)] with θ h1 h2 h3
  change turned q k (part (on q s) (measurableSet_on q s) ψ) θ = part (on q (k + s)) (measurableSet_on q (k + s)) (turned q k ψ) θ
  have e : -by_ q k + θ ∈ on q s ↔ θ ∈ on q (k + s) := by
    have h := step_turn k (-turn k + θ q)
    rw [add_neg_cancel_left] at h
    simp only [on, by_, mem_ofPred_eq, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same, h, add_right_inj]
  rw [h1, h3]
  by_cases hθ : θ ∈ on q (k + s)
  · rw [indicator_of_mem hθ, indicator_of_mem (e.mpr hθ), h2]
  · rw [indicator_of_notMem hθ, indicator_of_notMem (mt e.mp hθ)]

/-- **Two modes beat against each other.** What is read at `p` is shown in the beat of `q`. -/
def both (N : ℕ) [NeZero N] {p q : Nat.Primes} (h : p ≠ q) : Making Amp (ZMod N) where
  what := mode N p
  shown := beat (turned_turns q)
  blank := 0
  turn c := tilt (mode N q) c
  keeps a c ψ := tilt_comm (f := (mode N p).at_ a) (fun s x => (align N h).apart a s x) c ψ
  apart a b ψ := by
    change (mode N p).at_ a (beatPart (turned q) b ψ) = beatPart (turned q) b ((mode N p).at_ a ψ)
    rw [beatPart_apply, beatPart_apply, map_smul, map_sum]
    exact congrArg _ (sum_congr rfl fun k _ => by rw [map_smul]; exact congrArg _ ((align N h).keeps a k ψ))
  shows c ψ hψ := by
    replace hψ : beatPart (turned q) 0 ψ = ψ := hψ
    have h0 : ∀ k : ZMod N, turned q k ψ = ψ := fun k => by
      have := turn_beatPart (turned_turns q) 0 k ψ
      rwa [hψ, zero_mul, neg_zero, χ, AddChar.map_zero_eq_one, one_smul] at this
    change beatPart (turned q) c (tilt (mode N q) c ψ) = tilt (mode N q) c ψ
    rw [beatPart_of (c := c) fun k => by rw [turn_tilt (turned_mode q), h0], ite_eq_left rfl]

/-- **Neither mode comes first.** The state is turned by a phase, the product of the two readings. -/
theorem make_both {p q : Nat.Primes} (h : p ≠ q) (ψ : Amp) :
    (both N h).make ψ = ∑ c, ∑ s, χ (c * s) • (mode N q).at_ s ((mode N p).at_ c ψ) := by
  rw [Making.make_apply]
  exact sum_congr rfl fun c _ => tilt_apply _ _ _

/-- **THEOREM** (each makes the other's record). Exchange the two modes, and it is the same change. -/
theorem both_symm {p q : Nat.Primes} (h : p ≠ q) (ψ : Amp) : (both N h).make ψ = (both N h.symm).make ψ := by
  rw [make_both, make_both, sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun c _ =>
    congrArg₂ (fun z v => χ z • v) (mul_comm c s) ((align N h).apart c s ψ).symm

/-- **Each shows the other.** Where neither mode beat before, `q` now shows what `p` reads and `p` shows what `q` reads, each with
the weight it had. -/
theorem each_shows {p q : Nat.Primes} (h : p ≠ q) {ψ : Amp} (hq : (beat (turned_turns (N := N) q)).at_ 0 ψ = ψ)
    (hp : (beat (turned_turns (N := N) p)).at_ 0 ψ = ψ) (c : ZMod N) :
    ‖(beat (turned_turns q)).at_ c ((both N h).make ψ)‖ = ‖(mode N p).at_ c ψ‖ ∧
      ‖(beat (turned_turns p)).at_ c ((both N h).make ψ)‖ = ‖(mode N q).at_ c ψ‖ :=
  ⟨Making.norm_shown_make (M := both N h) hq c, by rw [both_symm]; exact Making.norm_shown_make (M := both N h.symm) hp c⟩

/-! ## From the undisturbed whole, for ever -/

/-- The undisturbed whole: the same amplitude everywhere. -/
def undisturbed : Amp := (memLp_const (1 : ℂ)).toLp

theorem undisturbed_ae : undisturbed =ᵐ[haar] fun _ => (1 : ℂ) := (memLp_const (1 : ℂ)).coeFn_toLp

omit [NeZero N] in
theorem turned_undisturbed (q : Nat.Primes) (k : ZMod N) : turned q k undisturbed = undisturbed := Lp.ext <| by
  filter_upwards [turned_ae q k undisturbed, undisturbed_ae,
    (measurePreserving_add_left haar (-by_ q k)).quasiMeasurePreserving.ae undisturbed_ae] with θ h1 h2 h3
  rw [h1, h2, h3]

theorem blank_of {q : Nat.Primes} {ψ : Amp} (h : ∀ k : ZMod N, turned q k ψ = ψ) : (beat (turned_turns (N := N) q)).at_ 0 ψ = ψ := by
  change beatPart (turned q) 0 ψ = ψ
  rw [beatPart_of (c := 0) fun k => by rw [h, zero_mul, neg_zero, χ, AddChar.map_zero_eq_one, one_smul], ite_eq_left rfl]

/-- **Undisturbed, the whole shows nothing at any mode.** -/
theorem undisturbed_blank (q : Nat.Primes) : (beat (turned_turns (N := N) q)).at_ 0 undisturbed = undisturbed :=
  blank_of (turned_undisturbed q)

/-- Each mode beats with the next, and the next with the one after. -/
def chain (N : ℕ) [NeZero N] (p : ℕ ↪ Nat.Primes) : ℕ → Amp
  | 0 => undisturbed
  | n + 1 => (both N (p.injective.ne n.lt_succ_self.ne)).make (chain N p n)

/-- What leaves both modes alone passes through their making. -/
theorem make_comm {p q : Nat.Primes} (h : p ≠ q) {f : Amp →ₗ[ℂ] Amp} (hp : ∀ s ψ, f ((mode N p).at_ s ψ) = (mode N p).at_ s (f ψ))
    (hq : ∀ s ψ, f ((mode N q).at_ s ψ) = (mode N q).at_ s (f ψ)) (ψ : Amp) :
    f ((both N h).make ψ) = (both N h).make (f ψ) := by
  rw [make_both, make_both, map_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [map_sum]
  exact sum_congr rfl fun s _ => by rw [map_smul, hq, hp]

theorem chain_turned (p : ℕ ↪ Nat.Primes) (m : ℕ) (k : ZMod N) (n : ℕ) (h : n < m) : turned (p m) k (chain N p n) = chain N p n := by
  induction n with
  | zero => exact turned_undisturbed _ _
  | succ n ih =>
    have c : ∀ i, i ≠ m → ∀ s ψ, (turned (p m) k).toLinearMap ((mode N (p i)).at_ s ψ) = (mode N (p i)).at_ s (turned (p m) k ψ) :=
      fun i hi s ψ => ((align N (p.injective.ne hi)).keeps s k ψ).symm
    change (turned (p m) k).toLinearMap _ = _
    rw [chain, make_comm _ (c n (by omega)) (c (n + 1) (by omega))]
    exact congrArg _ (ih (by omega))

theorem mode_comm (p q : Nat.Primes) (a b : ZMod N) (ψ : Amp) :
    (mode N p).at_ a ((mode N q).at_ b ψ) = (mode N q).at_ b ((mode N p).at_ a ψ) := by
  by_cases h : p = q
  · subst h
    by_cases hab : a = b
    · rw [hab]
    · rw [(mode N p).other a b ψ hab, (mode N p).other b a ψ (Ne.symm hab)]
  · exact (align N h).apart a b ψ

theorem undisturbed_reads (q : Nat.Primes) (c : ZMod N) : (mode N q).at_ c undisturbed ≠ 0 := fun h0 => by
  replace h0 : part (on q c) (measurableSet_on q c) undisturbed = 0 := h0
  have hs := share (N := N) (p := fun _ : Fin 1 => q) (Function.injective_of_subsingleton _) fun _ => c
  have hz : haar.real (WholeRecord.read N (fun _ : Fin 1 => q) ⁻¹' {fun _ => c}) = 0 := by
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
    refine Or.inl (measure_eq_zero_iff_ae_notMem.mpr ?_)
    filter_upwards [part_ae (on q c) (measurableSet_on q c) undisturbed, undisturbed_ae, Lp.coeFn_zero ℂ 2 haar] with θ h1 h2 h3 hm
    have hq : θ ∈ on q c := congrFun (show WholeRecord.read N (fun _ : Fin 1 => q) θ = fun _ => c from hm) 0
    rw [h0, h3, indicator_of_mem hq, h2] at h1
    exact zero_ne_one h1
  rw [hz] at hs
  exact absurd hs.symm (one_div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne N))))

theorem chain_reads (p : ℕ ↪ Nat.Primes) (q : Nat.Primes) (c : ZMod N) (n : ℕ) : (mode N q).at_ c (chain N p n) ≠ 0 := by
  induction n with
  | zero => exact undisturbed_reads q c
  | succ n ih =>
    rw [chain, make_comm _ (fun s ψ => mode_comm _ _ _ _ ψ) (fun s ψ => mode_comm _ _ _ _ ψ)]
    exact fun h => ih (Making.make_injective (h.trans (map_zero _).symm))

/-- **THEOREM** (the prime whole goes on making records for ever). It starts undisturbed. Each mode beats with the next. Each record is
new, says something, and is made by the state that the last one left. -/
def unending (hN : 2 ≤ N) (p : ℕ ↪ Nat.Primes) : History Amp (ZMod N) where
  making n := both N (p.injective.ne n.lt_succ_self.ne)
  state := chain N p
  step _ := rfl
  new n k h := blank_of fun j => chain_turned p (n + 1) j k (by omega)
  tells n := by
    have : Fact (1 < N) := ⟨hN⟩
    exact ⟨1, one_ne_zero, chain_reads p _ _ n⟩

/-- **The whole of the prime modes never comes back.** -/
theorem unending_never_returns (hN : 2 ≤ N) (p : ℕ ↪ Nat.Primes) : Function.Injective (chain N p) := (unending hN p).never_returns

end

end DimensionalUnification.Mutual

#print axioms DimensionalUnification.Mutual.both_symm
#print axioms DimensionalUnification.Mutual.each_shows
#print axioms DimensionalUnification.Mutual.unending
#print axioms DimensionalUnification.Mutual.unending_never_returns

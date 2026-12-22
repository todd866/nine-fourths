import Chapters.S5_CrossDomainCascade
import Chapters.S6_EmergentSpacetime

/-!
# Chapter 7: The Six-Regime Dimensional Classification Theorem

Six kinds of architecture, and what is proved about each. What bounds a memory is its number of **states**. Dimension enters
through the resolution at which each direction is read.

1. **A memoryless equation, or any system with at most `C` states** — fails even one latch, and for every `C` fails some finite
   bank of latches.
2. **Fixed compact extra dimensions (`M₄ × K_c`, Kaluza–Klein / strings)** — below the energy `1 / R_c` they add no mode at all.
   Read at `s` values a direction, `D` directions hold `s ^ D` states, so every finite `D` meets regime 1, plain `3+1` included
   (`finite_resolution_fails`). And with a fourth direction large enough to orbit in, no circular orbit is stable. The resolution
   matters: one direction read exactly holds every finite bank (`one_exact_direction_suffices`).
3. **A finite lossless whole** — every injective map is surjective and periodic, so it has no arrow.
4. **A reversible whole** — has no arrow of its own, and its entropy does not change. This does not rule it out: every lossless
   whole with an arrow is a part of a reversible one (`arrow_of_a_part`). The arrow belongs to the part.
5. **Direct `m`-bit collapse** — of bits that the collapse cannot predict, costs at least `m k_B T ln 2`. A `b`-bit anchor with
   `b < m` has the smaller floor `b k_B T ln 2`, and reversible expansion from it adds none.
6. **An infinite lossless whole** — one such system, an endless bank of latches with a tape (`latchTape`), has an arrow under every
   drive and does what every finite bank does.

All proofs use only Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace DimensionalUnification.S7

open DimensionalUnification.S0 DimensionalUnification.S1 DimensionalUnification.S2
open DimensionalUnification.S3 DimensionalUnification.S4 DimensionalUnification.S5
open DimensionalUnification.S6

noncomputable section

/-! ## Regime 2: a fixed number of dimensions -/

/-- Parameter record for a fixed-dimension compactified model `M_{macroDim} × K_{compactDim}`. -/
structure CompactifiedModel where
  macroDim : ℕ
  compactDim : ℕ
  radius : ℝ
  hRadius : 0 < radius

def CompactifiedModel.totalDim (C : CompactifiedModel) : ℕ := C.macroDim + C.compactDim
def CompactifiedModel.kkMass (C : CompactifiedModel) (n : ℕ) : ℝ := (n : ℝ) / C.radius

/-- Excited Kaluza–Klein modes decouple below probe energy `E < 1 / R_c`. -/
theorem kk_mass_gap_and_decoupling (C : CompactifiedModel) :
    C.kkMass 0 = 0 ∧
    0 < 1 / C.radius ∧
    (∀ n : ℕ, 1 ≤ n → 1 / C.radius ≤ C.kkMass n) ∧
    (∀ E : ℝ, E < 1 / C.radius → ∀ n : ℕ, 1 ≤ n → E < C.kkMass n) := by
  have h1pos : 0 < 1 / C.radius := one_div_pos.mpr C.hRadius
  have hgap : ∀ n : ℕ, 1 ≤ n → 1 / C.radius ≤ C.kkMass n := fun n hn => by
    unfold CompactifiedModel.kkMass
    exact div_le_div_of_nonneg_right (by exact_mod_cast hn) C.hRadius.le
  exact ⟨by simp [CompactifiedModel.kkMass], h1pos, hgap,
    fun E hE n hn => lt_of_lt_of_le hE (hgap n hn)⟩

/-- **Below the gap the compact directions add nothing**: the only mode within reach is the one that does not vary along them. -/
theorem compact_adds_no_mode (C : CompactifiedModel) {E : ℝ} (hE : E < 1 / C.radius) {n : ℕ} (h : C.kkMass n ≤ E) : n = 0 := by
  by_contra hn
  exact absurd h (not_le.mpr ((kk_mass_gap_and_decoupling C).2.2.2 E hE n (Nat.one_le_iff_ne_zero.mpr hn)))

/-- **Finite resolution.** `D` directions, each read to one of `s` values, hold `s ^ D` states. Whatever `s` and `D` are, some
finite bank of latches is beyond them. -/
theorem finite_resolution_fails (s D : ℕ) {θ_lo θ_hi : ℝ} (hlt : θ_lo < θ_hi) :
    ∃ n : ℕ, ∀ (b₀ : Fin n → Bool) (Q : HysteresisProg (Fin D → Fin s) (Fin n → ℝ) (Fin n → Bool)),
      ¬ (∀ xs, Q.run xs = (bankProg θ_lo θ_hi n b₀).run xs) := by
  obtain ⟨n, hn⟩ := fixed_dim_capacity_fails (s ^ D) hlt
  exact ⟨n, hn (Fin D → Fin s) (by simp)⟩

/-- Run a program on another state space, through a code `e` with a decoder `r`. -/
def carry {σ τ α β : Type*} (P : HysteresisProg σ α β) (e : σ → τ) (r : τ → σ) : HysteresisProg τ α β where
  init := e P.init
  step t a := (e (P.step (r t) a).1, (P.step (r t) a).2)

theorem carry_run {σ τ α β : Type*} (P : HysteresisProg σ α β) {e : σ → τ} {r : τ → σ} (h : ∀ s, r (e s) = s) (xs : List α) :
    (carry P e r).run xs = P.run xs := by
  have key : ∀ s, (carry P e r).runFrom (e s) xs = (e (P.runFrom s xs).1, (P.runFrom s xs).2) := by
    induction xs with
    | nil => exact fun _ => rfl
    | cons a as ih =>
      intro s
      have := ih (P.step s a).1
      simp only [HysteresisProg.runFrom_cons, carry, h] at this ⊢
      rw [this]
  exact congrArg Prod.snd (key P.init)

/-- **What finite resolution is worth.** One direction read exactly holds every finite bank of latches. So it is the number of
states, and not the number of dimensions, that `finite_resolution_fails` is about. -/
theorem one_exact_direction_suffices (θ_lo θ_hi : ℝ) (n : ℕ) (b₀ : Fin n → Bool) :
    ∃ Q : HysteresisProg ℝ (Fin n → ℝ) (Fin n → Bool), ∀ xs, Q.run xs = (bankProg θ_lo θ_hi n b₀).run xs := by
  have : Nonempty (Fin n → Bool) := ⟨b₀⟩
  let e : (Fin n → Bool) → ℝ := fun s => ((Fintype.equivFin (Fin n → Bool) s).val : ℝ)
  have he : Function.Injective e := fun a b h =>
    (Fintype.equivFin (Fin n → Bool)).injective (Fin.ext (Nat.cast_injective (R := ℝ) h))
  exact ⟨carry (bankProg θ_lo θ_hi n b₀) e (Function.invFun e), carry_run _ (Function.leftInverse_invFun he)⟩

/-- **Compactification dilemma:** for any fixed-dimension `CompactifiedModel C`, read at any finite resolution `s`:
1. some finite bank of latches is beyond its `s ^ totalDim` states;
2. below `1 / C.radius` its compact directions add no mode;
3. with `d ≥ 4` directions to orbit in, no circular orbit is a stable one. -/
theorem compactified_dim_dilemma (C : CompactifiedModel) (s : ℕ) {θ_lo θ_hi : ℝ} (hlt : θ_lo < θ_hi)
    {d : ℕ} (hd4 : 4 ≤ d) {L GM r₀ : ℝ} (hGM : 0 < GM) (hr₀ : 0 < r₀)
    (hcirc : effPotDeriv d L GM r₀ = 0) :
    (∃ n : ℕ, ∀ (b₀ : Fin n → Bool) (Q : HysteresisProg (Fin C.totalDim → Fin s) (Fin n → ℝ) (Fin n → Bool)),
      ¬ (∀ xs, Q.run xs = (bankProg θ_lo θ_hi n b₀).run xs)) ∧
    (∀ E : ℝ, E < 1 / C.radius → ∀ n : ℕ, C.kkMass n ≤ E → n = 0) ∧
    ¬ (0 < effPotSecondDeriv d L GM r₀) := by
  refine ⟨finite_resolution_fails s C.totalDim hlt, fun E hE n h => compact_adds_no_mode C hE h, fun hpos => ?_⟩
  have hlt4 := (ehrenfest_stability_iff_lt_four (by omega : 3 ≤ d) hGM hr₀ hcirc).mp hpos
  omega

/-! ## Regime 4: the arrow belongs to a part -/

/-- States with no past are given an endless supply of pasts. -/
private def completed {Ω : Type*} (W : InjectiveWhole Ω) :
    Ω ⊕ (((Set.range W.T)ᶜ : Set Ω) × ℕ) → Ω ⊕ (((Set.range W.T)ᶜ : Set Ω) × ℕ)
  | .inl w => .inl (W.T w)
  | .inr (c, 0) => .inl c.1
  | .inr (c, n + 1) => .inr (c, n)

private theorem completed_bijective {Ω : Type*} (W : InjectiveWhole Ω) : Function.Bijective (completed W) := by
  constructor
  · rintro (w | ⟨c, _ | n⟩) (w' | ⟨c', _ | n'⟩) h
    · exact congrArg _ (W.injective (Sum.inl.inj h))
    · exact absurd ⟨w, Sum.inl.inj h⟩ c'.2
    · exact absurd h (by simp [completed])
    · exact absurd ⟨w', (Sum.inl.inj h).symm⟩ c.2
    · have : c = c' := Subtype.ext (Sum.inl.inj h)
      rw [this]
    · exact absurd h (by simp [completed])
    · exact absurd h (by simp [completed])
    · exact absurd h (by simp [completed])
    · have h1 := Sum.inr.inj h
      simp only [Prod.mk.injEq] at h1
      rw [h1.1, h1.2]
  · rintro (w | ⟨c, n⟩)
    · by_cases hw : w ∈ Set.range W.T
      · obtain ⟨v, hv⟩ := hw
        exact ⟨.inl v, by simp [completed, hv]⟩
      · exact ⟨.inr (⟨w, hw⟩, 0), rfl⟩
    · exact ⟨.inr (c, n + 1), rfl⟩

/-- **The arrow belongs to the part.** Every lossless whole, with an arrow or without, is a part of a reversible whole, which has
none. -/
theorem arrow_of_a_part {Ω : Type*} (W : InjectiveWhole Ω) :
    ∃ (R : ReversibleWhole (Ω ⊕ (((Set.range W.T)ᶜ : Set Ω) × ℕ))) (ι : Ω → Ω ⊕ (((Set.range W.T)ᶜ : Set Ω) × ℕ)),
      Function.Injective ι ∧ (∀ w, R.T (ι w) = ι (W.T w)) ∧ ¬ R.toInjectiveWhole.HasIntrinsicForwardArrow :=
  ⟨⟨Equiv.ofBijective _ (completed_bijective W)⟩, Sum.inl, Sum.inl_injective, fun _ => rfl, bijective_no_intrinsic_arrow _⟩

/-! ## Regime 6: one system with both -/

/-- An endless bank of latches that writes each state it leaves onto a tape, under the drive `u`. Nothing is overwritten, so the
step is lossless. -/
def latchTape (θ_lo θ_hi : ℝ) (u : ℕ → ℝ) : InjectiveWhole ((ℕ → Bool) × List (ℕ → Bool)) where
  T s := (fun i => latchStep θ_lo θ_hi (u i) (s.1 i), s.1 :: s.2)
  injective _ _ h := by
    have h1 := List.cons.inj (congrArg Prod.snd h)
    exact Prod.ext h1.1 h1.2

/-- It has an arrow under every drive: no state with an empty tape has a past. -/
theorem latchTape_arrow (θ_lo θ_hi : ℝ) (u : ℕ → ℝ) : (latchTape θ_lo θ_hi u).HasIntrinsicForwardArrow := fun h => by
  obtain ⟨s, hs⟩ := h (fun _ => false, [])
  exact List.cons_ne_nil _ _ (congrArg Prod.snd hs)

/-- The same system as a program, started from the latches `b₀` with an empty tape and read at its latches. -/
def latchTapeProg (θ_lo θ_hi : ℝ) (b₀ : ℕ → Bool) :
    HysteresisProg ((ℕ → Bool) × List (ℕ → Bool)) (ℕ → ℝ) (ℕ → Bool) where
  init := (b₀, [])
  step s u := ((latchTape θ_lo θ_hi u).T s, ((latchTape θ_lo θ_hi u).T s).1)

/-- The first `n` entries of a sequence. -/
def first {α : Type*} (n : ℕ) (f : ℕ → α) : Fin n → α := fun i => f i

/-- **One system does what every finite bank does.** Under any history of drives, its first `n` latches read exactly as the bank
of `n` latches does, for every `n`. -/
theorem latchTape_holds_every_bank (θ_lo θ_hi : ℝ) (b₀ : ℕ → Bool) (n : ℕ) (xs : List (ℕ → ℝ)) :
    ((latchTapeProg θ_lo θ_hi b₀).run xs).map (first n) =
      (bankProg θ_lo θ_hi n (first n b₀)).run (xs.map (first n)) := by
  have key : ∀ s, ((latchTapeProg θ_lo θ_hi b₀).runFrom s xs).2.map (first n) =
      ((bankProg θ_lo θ_hi n (first n b₀)).runFrom (first n s.1) (xs.map (first n))).2 := by
    induction xs with
    | nil => exact fun _ => rfl
    | cons u us ih =>
      intro s
      simp only [HysteresisProg.runFrom_cons, List.map_cons]
      rw [ih]
      rfl
  exact key _

/-! ## The classification -/

/-- **Six-Regime Dimensional Classification Theorem.** What is proved about each of the six regimes listed at the head of this
file. Regimes 1 to 3 cannot do what is asked of them. Regime 4 cannot do it by itself, though some reversible whole has regime 6 as a part
(`arrow_of_a_part`). Regime 5 has the higher heat floor. Regime 6 is one system that has an arrow and holds every finite bank. -/
theorem dimensional_unification_classification
    {θ_lo θ_hi : ℝ} (hlt : θ_lo < θ_hi) (C_cap s : ℕ)
    (C_kk : CompactifiedModel)
    {Ω_fin Ω_rev Ω_dist : Type*} [Finite Ω_fin] [Fintype Ω_dist]
    (W_fin : InjectiveWhole Ω_fin) (W_rev : ReversibleWhole Ω_rev)
    (U_dist : Ω_dist ≃ Ω_dist) (p_dist : ProbDist Ω_dist)
    {bath : ThermalBath} {b m : ℕ} (hbm : b < m)
    (targetFull : Fin m → Bool)
    (fullProc : ThermodynamicProcess (Fin m → Bool) bath)
    (hinit : fullProc.initial = uniformBits m)
    (hfinal : fullProc.final = ProbDist.pointMass targetFull) :
    -- (1) A memoryless equation fails one latch, and at most `C_cap` states fail some finite bank
    (¬ (latchProg θ_lo θ_hi false).IsMemorylessEquation ∧
      ∃ n : ℕ, ∀ (τ : Type*) [Fintype τ], Fintype.card τ ≤ C_cap →
        ∀ (b₀ : Fin n → Bool) (Q : HysteresisProg τ (Fin n → ℝ) (Fin n → Bool)),
          ¬ (∀ xs, Q.run xs = (bankProg θ_lo θ_hi n b₀).run xs)) ∧
    -- (2) Compact extra dimensions, read at `s` values a direction, fail some finite bank, and add no mode below `1/R_c`
    ((∃ n : ℕ, ∀ (b₀ : Fin n → Bool) (Q : HysteresisProg (Fin C_kk.totalDim → Fin s) (Fin n → ℝ) (Fin n → Bool)),
        ¬ (∀ xs, Q.run xs = (bankProg θ_lo θ_hi n b₀).run xs)) ∧
      (∀ E : ℝ, E < 1 / C_kk.radius → ∀ n : ℕ, C_kk.kkMass n ≤ E → n = 0)) ∧
    -- (3) A finite lossless whole has no arrow
    (¬ W_fin.HasIntrinsicForwardArrow) ∧
    -- (4) A reversible whole has no arrow of its own, and its entropy does not change
    (¬ W_rev.toInjectiveWhole.HasIntrinsicForwardArrow ∧
      shannonEntropy (p_dist.mapEquiv U_dist) = shannonEntropy p_dist) ∧
    -- (5) The floor for `m` unpredictable bits is above the floor for a `b`-bit anchor
    ((m : ℝ) * (bath.kT * Real.log 2) ≤ fullProc.heat ∧
      (b : ℝ) * (bath.kT * Real.log 2) < (m : ℝ) * (bath.kT * Real.log 2) ∧
      0 < ((m - b : ℕ) : ℝ) * (bath.kT * Real.log 2)) ∧
    -- (6) One infinite lossless system has an arrow under every drive and does what every finite bank does
    ((∀ u, (latchTape θ_lo θ_hi u).HasIntrinsicForwardArrow) ∧
      ∀ (b₀ : ℕ → Bool) (n : ℕ) (xs : List (ℕ → ℝ)), ((latchTapeProg θ_lo θ_hi b₀).run xs).map (first n) =
        (bankProg θ_lo θ_hi n (first n b₀)).run (xs.map (first n))) :=
  ⟨⟨latchProg_not_memoryless hlt false, fixed_dim_capacity_fails C_cap hlt⟩,
    ⟨finite_resolution_fails s C_kk.totalDim hlt, fun _ hE _ h => compact_adds_no_mode C_kk hE h⟩,
    finite_injective_whole_no_arrow W_fin,
    ⟨bijective_no_intrinsic_arrow W_rev, reversible_bijection_zero_entropy_change U_dist p_dist⟩,
    let h := thermodynamic_incentive_for_reversible_expansion hbm targetFull fullProc hinit hfinal
    ⟨h.1, h.2.1, h.2.2.1⟩,
    ⟨latchTape_arrow θ_lo θ_hi, latchTape_holds_every_bank θ_lo θ_hi⟩⟩

end

end DimensionalUnification.S7

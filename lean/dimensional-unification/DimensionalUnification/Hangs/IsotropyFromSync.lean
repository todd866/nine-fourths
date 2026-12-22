import Mathlib

/-!
# Chapter 6b: Route B's `w = 9/4` from synchronisation

Distilled from `todd866/nine-fourths` (`Unification/IsotropyFromSync.lean`,
`PhaseFromTicks.lean`, `MutualTicks.lean`; `docs/NINE_FOURTHS.md` §0). Nothing here has a
position, a length, a metric, a light cone or a global clock: only phases, counts and which
registrations are written.

**Model.** A history of the job is an `m`-tuple of indices (`ZMod n` each, so `W = n^m`
histories). The readout `φ` sends a history to a phase combination, one phase per slot; along
slot `X` the phases are the orbit of one tick `ζ X`, a primitive `L X`-th root of unity (`L X`
is the extent along `X`). A registration is a combination the readout writes; its own count is
its class, the histories it merges.

**Chain.**
1. `count_eq_extent`: a count `T` separates every other phase along a direction by averaging
   over its own ticks iff `L ∣ T`, and passes through distinct phases iff `T ≤ L`; both iff
   `T = L`. So in a synchronised record every count equals every extent: one shared step, with
   no clock.
2. **NAMED HYPOTHESIS** `SeparationsShared` (premise 6 of nine-fourths `docs/ONTOLOGY.md`
   applied to separation: what a registration separates by its own count, it registers and is
   registered by). With count = extent it forces every combination to be written
   (`all_written`), so `V = T^d` and `W = T^(d+1)` (`isotropy_cover`).
3. `exponent`: `V = n^w`, `V = T^d`, `V T = n^m` give `w = m d/(d + 1)`.
4. `routeB_of_sync`: with one direction per slot (`d = m`), `w = m²/(m + 1)` and Route B's
   matching dimension `w/(m − w)` is the number of directions. `nine_fourths_of_sync`: at
   `m = 3` (the three indices of the non-cancelling job), `w = 9/4` and
   `S6.nine_fourths_matching_dim_eq_three` returns `d = 3`.
5. `witness`: the hypotheses hold together at every scale `n = s⁴` (each index mod `s³`).

**What stays a hypothesis.** `SeparationsShared`; synchronisation (`Separates ∧ NoWinding` for
every written registration); one direction per slot of a history. COMPARISON (not ported, needs
the Kronecker density of the prime flow): nine-fourths `MutualTicks.not_locked` shows directions
carried by distinct primes are never locked, so the record's directions are independent; that
does not supply `SeparationsShared` (a visit is a registration only if written).
-/

namespace DimensionalUnification.S6b

open Finset

/-! ## 1. A registration's own count is the extent -/

/-- Averaged over its own `T` ticks, the readout kills the cross term with every other phase. -/
def Separates (ζ : ℂ) (L T : ℕ) : Prop :=
  ∀ m, 0 < m → m < L → ∑ t ∈ range T, (ζ ^ m) ^ t = 0

/-- The `T` phases the registration passes through are distinct. -/
def NoWinding (ζ : ℂ) (T : ℕ) : Prop :=
  Set.InjOn (fun t : ℕ => ζ ^ t) (Set.Iio T)

/-- **THEOREM** (two bounds meet). Separating and not winding iff the count is the extent. -/
theorem count_eq_extent {ζ : ℂ} {L T : ℕ} (hζ : IsPrimitiveRoot ζ L) (hL : 0 < L) (hT : 0 < T) :
    Separates ζ L T ∧ NoWinding ζ T ↔ T = L := by
  have hsep : Separates ζ L T ↔ L ∣ T := by
    refine ⟨fun h => ?_, fun hdvd m hm hmL => ?_⟩
    · rcases Nat.lt_or_ge L 2 with hL2 | hL2
      · obtain rfl : L = 1 := by omega
        exact one_dvd T
      · have h1 := h 1 one_pos (by omega)
        have hne : ζ ≠ 1 := hζ.ne_one (by omega)
        rw [pow_one, geom_sum_eq hne, div_eq_zero_iff] at h1
        rcases h1 with h1 | h1
        · exact (hζ.pow_eq_one_iff_dvd T).1 (sub_eq_zero.1 h1)
        · exact absurd (sub_eq_zero.1 h1) hne
    · have hne : ζ ^ m ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hm.ne' hmL
      rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul,
        (hζ.pow_eq_one_iff_dvd T).2 hdvd, one_pow, sub_self, zero_div]
  have hwind : NoWinding ζ T ↔ T ≤ L := by
    refine ⟨fun h => ?_, fun hle i hi j hj hij =>
      hζ.pow_inj (lt_of_lt_of_le hi hle) (lt_of_lt_of_le hj hle) hij⟩
    by_contra hlt
    have := h (show (0 : ℕ) ∈ Set.Iio T from hT) (show L ∈ Set.Iio T from by
      simp only [Set.mem_Iio]; omega) (by simp [hζ.pow_eq_one])
    omega
  rw [hsep, hwind]
  exact ⟨fun ⟨hd, hle⟩ => le_antisymm hle (Nat.le_of_dvd hT hd), fun h => ⟨h ▸ dvd_rfl, h.le⟩⟩

/-! ## 2. Shared separations: every combination is written -/

variable {d : ℕ} {L : Fin d → ℕ} [∀ X, NeZero (L X)]

/-- Phase combinations: along `X` a power of one tick of order `L X`. -/
abbrev Phase (L : Fin d → ℕ) := (X : Fin d) → ZMod (L X)

/-- One tick along `X` alone. -/
def axis (L : Fin d → ℕ) (X : Fin d) : Phase L := Pi.single X 1

/-- `r` registers `c`: `c` is written and `r`'s own count passes through it along a direction. -/
def Registers (S : Set (Phase L)) (T : ℕ) (r c : Phase L) : Prop :=
  c ∈ S ∧ ∃ X, ∃ m < T, c = r + m • axis L X

/-- **NAMED HYPOTHESIS** (premise 6 applied to separation). Every phase a written registration
separates by its own count `T` is one it registers and is registered by. -/
def SeparationsShared (S : Set (Phase L)) (T : ℕ) : Prop :=
  ∀ r ∈ S, ∀ X, ∀ m, 0 < m → m < T →
    Registers S T r (r + m • axis L X) ∧ Registers S T (r + m • axis L X) r

/-- **THEOREM**. With every extent equal to the count, shared separations write every
combination (one written registration suffices). -/
theorem all_written {S : Set (Phase L)} {T : ℕ} (hT : ∀ X, L X = T) (hsh : SeparationsShared S T)
    {r : Phase L} (hr : r ∈ S) (c : Phase L) : c ∈ S := by
  have step : ∀ X, ∀ c ∈ S, c + axis L X ∈ S := fun X c hc => by
    by_cases h2 : 2 ≤ T
    · simpa using (hsh c hc X 1 one_pos (by omega)).1.1
    · have h1 : L X = 1 := by have := NeZero.ne (L X); have := hT X; omega
      have : axis L X = 0 := by
        ext1 Y; by_cases hY : Y = X
        · subst hY
          have : Subsingleton (ZMod (L Y)) := by rw [h1]; infer_instance
          exact Subsingleton.elim _ _
        · simp [axis, hY]
      simpa [this] using hc
  let M : AddSubmonoid (Phase L) :=
    { carrier := {g | ∀ c ∈ S, c + g ∈ S}
      zero_mem' := fun c hc => by simpa using hc
      add_mem' := fun {_ b} ha hb c hc => by rw [← add_assoc]; exact hb _ (ha c hc) }
  have hsum : c - r = ∑ X, ((c - r) X).val • axis L X := by
    ext1 Y
    rw [Finset.sum_apply, Finset.sum_eq_single Y (fun X _ hXY => by simp [axis, Ne.symm hXY])
      (by simp), Pi.smul_apply, axis, Pi.single_eq_same, nsmul_one, ZMod.natCast_zmod_val]
  have hM : c - r ∈ M := hsum ▸ M.sum_mem fun X _ => M.nsmul_mem (step X) _
  simpa using hM r hr

/-! ## 3. Isotropy and the cover, from the record's own counts -/

variable {H : Type*} [Fintype H]

/-- **THEOREM** (isotropy). A readout whose written registrations, each counting its own class,
are synchronised in `d ≥ 1` directions and share their separations has `V = T^d` registrations
and `W = T^(d+1)` histories, `T` any registration's class. -/
theorem isotropy_cover (hd : 0 < d) (φ : H → Phase L) {ζ : Fin d → ℂ}
    (hζ : ∀ X, IsPrimitiveRoot (ζ X) (L X))
    (hsync : ∀ c ∈ univ.image φ, ∀ X,
      Separates (ζ X) (L X) (univ.filter (φ · = c)).card ∧
        NoWinding (ζ X) (univ.filter (φ · = c)).card)
    {r : Phase L} (hr : r ∈ univ.image φ)
    (hsh : SeparationsShared (univ.image φ : Set (Phase L)) (univ.filter (φ · = r)).card) :
    (univ.image φ).card = (univ.filter (φ · = r)).card ^ d ∧
      Fintype.card H = (univ.filter (φ · = r)).card ^ (d + 1) := by
  have hL : ∀ X, 0 < L X := fun X => Nat.pos_of_ne_zero (NeZero.ne (L X))
  have hcls : ∀ c ∈ univ.image φ, 0 < (univ.filter (φ · = c)).card := fun c hc => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.card_pos.2 ⟨x, by simp⟩
  have one_step : ∀ c ∈ univ.image φ, ∀ X, (univ.filter (φ · = c)).card = L X :=
    fun c hc X => (count_eq_extent (hζ X) (hL X) (hcls c hc)).1 (hsync c hc X)
  have hu : univ.image φ = univ := Finset.eq_univ_of_forall fun c =>
    Finset.mem_coe.1 (all_written (fun X => (one_step r hr X).symm) hsh hr c)
  have hV : (univ.image φ).card = (univ.filter (φ · = r)).card ^ d := by
    rw [hu, card_univ, Fintype.card_pi]
    simp only [ZMod.card, ← one_step r hr, prod_const, card_univ, Fintype.card_fin]
  refine ⟨hV, ?_⟩
  rw [← card_univ, card_eq_sum_card_image φ univ, sum_congr rfl fun c hc =>
    (one_step c hc ⟨0, hd⟩).trans (one_step r hr ⟨0, hd⟩).symm, sum_const, smul_eq_mul, hV,
    pow_succ]

/-! ## 4. The whole's exponent and Route B -/

/-- **THEOREM**. Cells `V = n^w`, `V = T^d`, `V T = n^m` with `n > 1`, `T > 0`:
`w = m d/(d + 1)`. -/
theorem exponent {n V T m w : ℝ} {d : ℕ} (hn : 1 < n) (hT : 0 < T) (hV : V = n ^ w)
    (iso : V = T ^ d) (cov : V * T = n ^ m) : w = m * d / (d + 1) := by
  have hn0 : 0 < n := by linarith
  have hTeq : T = n ^ (m - w) := by
    rw [Real.rpow_sub hn0, ← cov, hV]; field_simp
  have key : n ^ w = n ^ ((m - w) * d) := by
    rw [← hV, iso, hTeq, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
  have hw : w = (m - w) * d :=
    le_antisymm ((Real.rpow_le_rpow_left_iff hn).1 key.le)
      ((Real.rpow_le_rpow_left_iff hn).1 key.ge)
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  field_simp
  linarith

/-- **THEOREM** (Route B from synchronisation). The job's `n^m` histories (`m ≥ 1` index slots,
`n > 1`), read out one phase per slot. Under synchronisation and `SeparationsShared`, the whole's
exponent `w = log_n V` is `m²/(m + 1)` and Route B's matching dimension `w/(m − w)` is the number
of directions `m`. -/
theorem routeB_of_sync {m n : ℕ} [NeZero n] (hm : 0 < m) (hn : 1 < n) {L : Fin m → ℕ} [∀ X, NeZero (L X)]
    (φ : (Fin m → ZMod n) → Phase L) {ζ : Fin m → ℂ} (hζ : ∀ X, IsPrimitiveRoot (ζ X) (L X))
    (hsync : ∀ c ∈ univ.image φ, ∀ X,
      Separates (ζ X) (L X) (univ.filter (φ · = c)).card ∧
        NoWinding (ζ X) (univ.filter (φ · = c)).card)
    {r : Phase L} (hr : r ∈ univ.image φ)
    (hsh : SeparationsShared (univ.image φ : Set (Phase L)) (univ.filter (φ · = r)).card) :
    Real.logb n (univ.image φ).card = m * m / (m + 1) ∧
      (m : ℝ) = Real.logb n (univ.image φ).card / (m - Real.logb n (univ.image φ).card) := by
  obtain ⟨hV, hW⟩ := isotropy_cover hm φ hζ hsync hr hsh
  set T := (univ.filter (φ · = r)).card
  have hT : 0 < T := Finset.card_pos.2 (by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hr; exact ⟨x, by simp [hx]⟩)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hVpos : (0 : ℝ) < (univ.image φ).card := by rw [hV]; positivity
  have hw := exponent (n := n) (T := T) (m := m) (d := m) hn1 (by exact_mod_cast hT)
    (Real.rpow_logb (by linarith) hn1.ne' hVpos).symm (by exact_mod_cast hV) (by
      rw [Real.rpow_natCast, hV]; norm_cast
      rw [← pow_succ, ← hW, Fintype.card_fun, ZMod.card, Fintype.card_fin])
  refine ⟨hw, ?_⟩
  rw [hw]
  have : (0 : ℝ) < m + 1 := by positivity
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

/-- **THEOREM** (`9/4` from synchronisation). At the three indices of the non-cancelling job,
the hypotheses give `w = 9/4`, and Route B (`S6.nine_fourths_matching_dim_eq_three`) returns
`d = 3` directions from that `w`. -/
theorem nine_fourths_of_sync {n : ℕ} [NeZero n] (hn : 1 < n) {L : Fin 3 → ℕ} [∀ X, NeZero (L X)]
    (φ : (Fin 3 → ZMod n) → Phase L) {ζ : Fin 3 → ℂ} (hζ : ∀ X, IsPrimitiveRoot (ζ X) (L X))
    (hsync : ∀ c ∈ univ.image φ, ∀ X,
      Separates (ζ X) (L X) (univ.filter (φ · = c)).card ∧
        NoWinding (ζ X) (univ.filter (φ · = c)).card)
    {r : Phase L} (hr : r ∈ univ.image φ)
    (hsh : SeparationsShared (univ.image φ : Set (Phase L)) (univ.filter (φ · = r)).card) :
    Real.logb n (univ.image φ).card = 9 / 4 ∧
      ∀ d : ℕ, (d : ℝ) = Real.logb n (univ.image φ).card / (3 - Real.logb n (univ.image φ).card)
        ↔ d = 3 := by
  have hw := (routeB_of_sync (by norm_num) hn φ hζ hsync hr hsh).1
  norm_num at hw
  refine ⟨hw, fun d => ?_⟩
  rw [hw, show ((9 : ℝ) / 4) / (3 - 9 / 4) = 3 by norm_num]
  exact_mod_cast Iff.rfl

/-! ## 5. The hypotheses are met at every scale -/

/-- **THEOREM** (witness). For every `s ≥ 2`, the job's triples at `n = s⁴`, read out by each
index modulo `s³` with tick `exp(2πi/s³)`: every registration is synchronised, separations are
shared, so `nine_fourths_of_sync` applies. -/
theorem witness {s : ℕ} [NeZero s] (hs : 2 ≤ s) :
    let φ : (Fin 3 → ZMod (s ^ 4)) → Phase (fun _ : Fin 3 => s ^ 3) :=
      fun x (X : Fin 3) => ZMod.castHom (pow_dvd_pow s (by norm_num : 3 ≤ 4)) _ (x X)
    (∀ c ∈ univ.image φ,
      Separates (Complex.exp (2 * Real.pi * Complex.I / (s ^ 3 : ℕ))) (s ^ 3)
          (univ.filter (φ · = c)).card ∧
        NoWinding (Complex.exp (2 * Real.pi * Complex.I / (s ^ 3 : ℕ)))
          (univ.filter (φ · = c)).card) ∧
      SeparationsShared (univ.image φ : Set (Phase (fun _ : Fin 3 => s ^ 3))) (s ^ 3) ∧
      Real.logb (s ^ 4 : ℕ) (univ.image φ).card = 9 / 4 := by
  intro φ
  have hdvd := pow_dvd_pow s (by norm_num : 3 ≤ 4)
  have hu : univ.image φ = univ := Finset.eq_univ_of_forall fun c => Finset.mem_image.2
    ⟨fun X => (ZMod.castHom_surjective hdvd (c X)).choose, mem_univ _,
      funext fun X => (ZMod.castHom_surjective hdvd (c X)).choose_spec⟩
  -- every class is the class of `0` moved, so all classes are equal: `s¹²/s⁹ = s³`
  have hmove : ∀ c, (univ.filter (φ · = c)).card = (univ.filter (φ · = 0)).card := fun c => by
    obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.1 (hu ▸ mem_univ c : c ∈ univ.image φ)
    refine Finset.card_nbij' (· - x₀) (· + x₀) ?_ ?_ ?_ ?_ <;> intro x hx <;>
      simp_all [φ, funext_iff]
  have hcls : ∀ c, (univ.filter (φ · = c)).card = s ^ 3 := fun c => by
    have hH := card_eq_sum_card_image φ univ
    rw [hu, sum_congr rfl fun c _ => hmove c, sum_const, card_univ, card_univ,
      Fintype.card_pi, Fintype.card_pi] at hH
    simp only [ZMod.card, prod_const, card_univ, Fintype.card_fin, smul_eq_mul] at hH
    rw [hmove c]
    refine Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (s ^ 3) ^ 3) ?_
    rw [← hH]; ring
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (s ^ 3 : ℕ))) (s ^ 3) :=
    Complex.isPrimitiveRoot_exp _ (by positivity)
  have hsync : ∀ c ∈ univ.image φ, ∀ X : Fin 3,
      Separates (Complex.exp (2 * Real.pi * Complex.I / (s ^ 3 : ℕ))) (s ^ 3)
          (univ.filter (φ · = c)).card ∧
        NoWinding (Complex.exp (2 * Real.pi * Complex.I / (s ^ 3 : ℕ)))
          (univ.filter (φ · = c)).card := fun c _ _ => by
    rw [hcls c]; exact (count_eq_extent hζ (by positivity) (by positivity)).2 rfl
  have hsh : SeparationsShared (univ.image φ : Set (Phase (fun _ : Fin 3 => s ^ 3))) (s ^ 3) :=
    fun r _ X m _ hm => by
      simp only [Registers, hu, coe_univ, Set.mem_univ, true_and]
      refine ⟨⟨X, m, hm, rfl⟩, X, s ^ 3 - m, by omega, ?_⟩
      rw [add_assoc, ← add_nsmul, Nat.add_sub_cancel' hm.le]
      have : (s ^ 3) • axis (fun _ : Fin 3 => s ^ 3) X = 0 := by
        ext1 Y; by_cases h : Y = X
        · subst h; simp only [Pi.smul_apply, axis, Pi.single_eq_same, nsmul_one,
            ZMod.natCast_self, Pi.zero_apply]
        · simp [axis, h]
      rw [this, add_zero]
  have hr : (0 : Phase (fun _ : Fin 3 => s ^ 3)) ∈ univ.image φ := hu ▸ mem_univ _
  refine ⟨fun c hc => hsync c hc 0, hsh, ?_⟩
  have := (nine_fourths_of_sync (n := s ^ 4) (by nlinarith [pow_le_pow_left₀ (by norm_num : 0 ≤ 2) hs 4]) φ (fun _ => hζ) hsync hr (by rw [hcls 0]; exact hsh)).1
  exact_mod_cast this

end DimensionalUnification.S6b

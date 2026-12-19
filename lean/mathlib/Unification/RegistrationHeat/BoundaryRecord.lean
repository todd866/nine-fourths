import Unification.RegistrationHeat.HorizonCollapse
import Unification.RegistrationHeat.GrowingRecord

/-!
# The horizon has no interior: the boundary record

Section P (`HorizonCollapse`) proved that a cut registers an exchange exactly when the exchange is
one-way for it, at `crossCount × log₂ |S|` bits a step, and that with local exchange only boundary
links carry content out. Its models store what crossed in an interior (a box of `N^D` modes behind
the face), so the links a cut holds grow like `N^{(D−1)/D}` in the content `N` it has registered,
or not at all (`fixed_rate_not_gain`). This module defines the other storage, the **boundary
record**: every unit of content that crosses one-way becomes a record entry that keeps one exchange
link to the outside and has none to a mode behind it. It proves what follows, which premises force
which part of it, and the contrast with interior storage.

Upstream of spacetime there are only modes, registrations and exchange links. An *entry* is an
entry of the record (a mode holding what crossed); it has no side length and no position. A *link*
is an exchange link: a pair of modes that can swap content.

**§1 The storage graph.** `Storage E O`: entries `E`, outside modes `O`; `out e` are the outside
modes entry `e` has an exchange link to, `behind e` the entries it has a link to. `links` counts
the links from the record to the outside.
* **NAMED HYPOTHESIS** `Storage.NoInterior`: every entry has exactly one link to the outside and
  none to an entry behind it.
* **NAMED HYPOTHESIS** `EntryPerBit E₀ c t`: the entries are the starting ones `E₀` and one for
  each unit that crossed at each step `k < t` (`c k` units at step `k`), and nothing else.
* `links_eq_card` (THEOREM): with no interior the links are the entries.
* `links_eq_start_add_crossed` (THEOREM, step 1(a)): with both, the links held at step `t` are the
  links at the start plus the units that crossed: `L_t = L₀ + Σ_{k<t} c k`. Gain = crossed, exactly.
* `links_gain_eq_bits` (THEOREM): for an exchange `σ` and the cut's region `Q`, one entry per unit
  crossing out at each of `t` steps: `L_t · log₂ |S| = L₀ · log₂ |S| + count(t + 1)`, where
  `count` is the cut's description record (`count_exchange`). The unit is `log₂ |S|` bits per link
  (one mode's content); for `|S| = 2` the link gain is the bit count.

**§2 Which premises force it** (step 1(b)).
* `zero_count_entries_ge` (THEOREM): at the inflow horizon of `|Y|` links (`HorizonCollapse`),
  every record that keeps its latest observation, holds its memory in `|E|` modes of `|S|` states,
  and has count zero up to step `t` (it pays no forced heat: premise 0) has `|E| ≥ t · |Y|`: at
  least one entry per unit crossed. `zero_count_capacity_ge`: for any finite memory,
  `log₂ |M| ≥ t · |Y| · log₂ |S|`.
* `fixed_entries_unending` (THEOREM): a record held in a fixed set of entries (for instance an
  interior that does not grow with what crossed, or the fixed face of section P) has an unending
  count: it pays at every step, forever.
* `least_entries_zero_heat` (THEOREM): D¹²'s first-blank record of `J` arrivals exports no heat
  exactly when it has at least `J` entries, so the least such record has exactly `J`: one entry per
  registered tick. Spare entries also cost nothing (`GrowingRecord.growth_heat_zero_iff`), so least
  forced heat bounds the entries from below only.
* `interior_reversible` (THEOREM): the interior storage of section P (the inflow whole) is a
  bijection of the whole. Reversibility of the whole does not exclude interior storage.
* So: the lower half of `EntryPerBit` (at least one entry per unit crossed) is a THEOREM from
  premise 0 for every record that keeps what the cut sees. Its upper half (no entry without a
  unit) and `NoInterior` (each entry stays one link to the outside, none behind) are NOT derived:
  no premise in `docs/ONTOLOGY.md` excludes an entry with a second link, a blank entry, or an entry
  behind another one, since none of these costs heat.

**§3 Interior against boundary** (step 1(c)).
* `interior_links_pow_le` (THEOREM): a box of `N^{d+1}` modes behind a cut, under any `Local`
  exchange, exchanges through at most `2(d+1) N^d` links, so `L^{d+1} ≤ (2(d+1))^{d+1} (N^{d+1})^d`:
  links `∝ content^{d/(d+1)}`, i.e. `L ∝ N^{(D−1)/D}`.
* `sublinear_near_quadratic` (THEOREM): a count that grows like `n^{2m/(m+1)}` (`g^{m+1} ≤ K n^{2m}`)
  stays within a bounded distance of `a n²` only if `a = 0`.
* `interior_not_balance` (THEOREM): along a null ray the content crossing a pencil grows like `t²`
  (`bits_smul`); if a `CrossSection`'s gain along the ray stays within a bounded distance of the
  links an interior store holds, the generator does not focus (`δA = 0`). Interior storage cannot
  carry the balance wherever anything focuses; for the fixed face this is `fixed_rate_not_gain`.
* `boundary_links_linear` (THEOREM): the boundary record holds `L₀ + N` links after `N` units.

COMPARISON (standard, not used): a black hole's area is proportional to the entropy it has
absorbed, exponent one in `N`, as for the boundary record and not for interior storage.
-/

namespace Unification.RegistrationCore.BoundaryRecord

open TimeFromReversibleWhole LightSubstrate ExchangeSpace HorizonCollapse Finset

noncomputable section

/-! ## §1 The storage graph -/

/-- **A record behind a one-way cut, as an exchange graph.** Entries `E` (the modes that hold what
crossed) and outside modes `O`; `out e` are the outside modes entry `e` has an exchange link to,
`behind e` the entries it has an exchange link to. -/
structure Storage (E O : Type*) where
  out : E → Finset O
  behind : E → Finset E

namespace Storage

variable {E O : Type*} [Fintype E] (st : Storage E O)

/-- The **links the record holds**: exchange links from its entries to the outside. -/
def links : ℕ := ∑ e, (st.out e).card

/-- **NAMED HYPOTHESIS** (`NoInterior`): every entry keeps exactly one exchange link to the outside
and has none to an entry behind it. -/
def NoInterior : Prop := ∀ e, (st.out e).card = 1 ∧ st.behind e = ∅

/-- **THEOREM**. With no interior, the record holds one link per entry. -/
theorem links_eq_card (h : st.NoInterior) : st.links = Fintype.card E := by
  simp [links, fun e => (h e).1]

end Storage

/-- **NAMED HYPOTHESIS** (`EntryPerBit`): the entries at step `t` are the starting entries `E₀` and
one entry for each unit of content that crossed one-way at each step `k < t` (`c k` units at step
`k`), and nothing else. -/
def EntryPerBit (E : Type*) (E₀ : Type*) (c : ℕ → ℕ) (t : ℕ) : Prop :=
  Nonempty (E ≃ E₀ ⊕ Σ k : Fin t, Fin (c k))

/-- **THEOREM** (step 1(a): gain = crossed, exactly). A record with no interior whose entries are
one per unit crossed holds, at step `t`, the links it held at the start plus the units that
crossed: `L_t = L₀ + Σ_{k<t} c k`. -/
theorem links_eq_start_add_crossed {E O E₀ : Type*} [Fintype E] [Fintype E₀] (st : Storage E O)
    (hI : st.NoInterior) {c : ℕ → ℕ} {t : ℕ} (hE : EntryPerBit E E₀ c t) :
    st.links = Fintype.card E₀ + ∑ k ∈ range t, c k := by
  obtain ⟨e⟩ := hE
  rw [st.links_eq_card hI, Fintype.card_congr e, Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => c k) t]

/-- **THEOREM** (the unit, stated). Let the cut hold the finite region `Q` of the modes `ι` (states
`S`) under the exchange `σ`, and store, at each of `t` steps, one entry for each link carrying
content out of `Q` (`crossCount σ Q` per step), with no interior. Then the links held times the
bits per link equal the links held at the start times the bits per link plus the count of the
cut's description record: `L_t · log₂ |S| = L₀ · log₂ |S| + count(t + 1)`. One link per unit of
`log₂ |S|` bits; for `|S| = 2`, one link per bit. -/
theorem links_gain_eq_bits {ι S E O E₀ : Type*} [DecidableEq ι] [Fintype S] [DecidableEq S]
    [Nonempty S] [Fintype E] [Fintype E₀] (σ : Equiv.Perm ι) (Q : Finset ι) (m₀ : Q → S)
    (st : Storage E O) (hI : st.NoInterior) {t : ℕ}
    (hE : EntryPerBit E E₀ (fun _ => crossCount σ Q) t) :
    (st.links : ℝ) * Real.logb 2 (Fintype.card S) =
      Fintype.card E₀ * Real.logb 2 (Fintype.card S) +
        (cutCount (exchangeWhole (S := S) σ).toForwardWhole (descRecord (ExchangeSpace.restrict Q)) m₀).count
          (t + 1) := by
  rw [links_eq_start_add_crossed st hI hE, count_exchange]
  simp only [sum_const, card_range, smul_eq_mul]
  push_cast; ring

/-! ## §2 Which premises force it -/

/-- **THEOREM** (premise 0 forces at least one entry per unit, as capacity). At the inflow horizon
of `|Y|` links with `|S|` states each, every finite record that reads the horizon layer, keeps its
latest observation and has count zero up to step `t` has `log₂ |M| ≥ t · |Y| · log₂ |S|`. -/
theorem zero_count_capacity_ge {Y S M : Type*} [Fintype Y] [DecidableEq Y] [Fintype S]
    [DecidableEq S] [Nonempty S] [Fintype M] [DecidableEq M]
    (C : FiniteCut (ℤ → (Y → S)) (Y → S) M) (hobs : ∀ x, C.obs x = x 0) (hK : KeepsLatest C)
    (m₀ : M) {t : ℕ} (h0 : (cutCount inflowWhole C m₀).count t = 0) :
    t * (Fintype.card Y * Real.logb 2 (Fintype.card S)) ≤ Real.logb 2 (Fintype.card M) := by
  have h := horizon_links_count_ge C hobs hK m₀ t
  linarith

/-- **THEOREM** (premise 0 forces at least one entry per unit crossed). At the inflow horizon of
`|Y|` links with `|S| ≥ 2` states each, every record that reads the horizon layer, keeps its latest
observation, holds its memory in the states of `|E|` modes (`M = E → S`), and pays no forced heat
up to step `t` (count zero) has at least `t · |Y|` entries: one per unit that crossed. -/
theorem zero_count_entries_ge {Y S E : Type*} [Fintype Y] [DecidableEq Y] [Fintype S]
    [DecidableEq S] [Nonempty S] [Fintype E] [DecidableEq E] (hS : 2 ≤ Fintype.card S)
    (C : FiniteCut (ℤ → (Y → S)) (Y → S) (E → S)) (hobs : ∀ x, C.obs x = x 0)
    (hK : KeepsLatest C) (m₀ : E → S) {t : ℕ} (h0 : (cutCount inflowWhole C m₀).count t = 0) :
    t * Fintype.card Y ≤ Fintype.card E := by
  have h := zero_count_capacity_ge C hobs hK m₀ h0
  rw [Fintype.card_fun, Nat.cast_pow, Real.logb_pow] at h
  have hl : 0 < Real.logb 2 (Fintype.card S) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < Fintype.card S))
  have : (t : ℝ) * Fintype.card Y ≤ Fintype.card E := by nlinarith
  exact_mod_cast this

/-- **THEOREM** (a record held in a fixed set of entries pays forever). At the inflow horizon, a
record whose memory is the states of a fixed finite set of entries (`M = E → S`, `E` not growing
with what crossed), that reads the horizon layer and keeps its latest observation, has an unending
count. -/
theorem fixed_entries_unending {Y S E : Type*} [Fintype Y] [DecidableEq Y] [Fintype S]
    [DecidableEq S] [Nonempty S] [Nonempty Y] [Fintype E] [DecidableEq E]
    (hS : 2 ≤ Fintype.card S) (C : FiniteCut (ℤ → (Y → S)) (Y → S) (E → S))
    (hobs : ∀ x, C.obs x = x 0) (hK : KeepsLatest C) (m₀ : E → S) :
    (cutCount inflowWhole C m₀).Unending := by
  refine horizon_unending ?_ C hobs hK m₀
  rw [Fintype.card_fun]
  calc 2 ≤ Fintype.card S := hS
    _ = Fintype.card S ^ 1 := (pow_one _).symm
    _ ≤ Fintype.card S ^ Fintype.card Y :=
        Nat.pow_le_pow_right (by omega) Fintype.card_pos

open HorizonPencil in
/-- **THEOREM** (the least record that pays nothing has one entry per tick). D¹²'s first-blank
record of `J` fair ticks into `N` entries exports no heat exactly when `J ≤ N`; the least number of
entries with which it exports none is `J`. -/
theorem least_entries_zero_heat {M₀ : Type} [Fintype M₀] [DecidableEq M₀]
    (μ₀ : Landauer.ProbDist M₀) (bath : Landauer.ThermalBath) (J : ℕ) :
    IsLeast {N | (tickRecord N μ₀ bath).heat 0 J = 0} J :=
  ⟨(GrowingRecord.growth_heat_zero_iff J μ₀ bath J).2 le_rfl,
    fun _ hN => (GrowingRecord.growth_heat_zero_iff _ μ₀ bath J).1 hN⟩

/-- **THEOREM** (reversibility does not select). The interior storage of section P, the inflow
whole in which what crosses layer `0` moves on behind it, is a bijection of the whole. -/
theorem interior_reversible {L : Type*} : Function.Bijective (inflowWhole (L := L)).T :=
  (inflow (L := L)).bijective

/-! ## §3 Interior against boundary -/

/-- **THEOREM** (interior storage: links `∝ content^{(D−1)/D}`). A box of `N^{d+1}` modes, under any
local exchange, exchanges content out through at most `2 (d+1) N^d` links, so the links `L` and the
content `N^{d+1}` it holds obey `L^{d+1} ≤ (2(d+1))^{d+1} (N^{d+1})^d`. -/
theorem interior_links_pow_le {d N : ℕ} (hN : 2 ≤ N) {σ : Equiv.Perm (Fin (d + 1) → ℤ)}
    (hσ : Local σ) :
    crossCount σ (box (d + 1) N) ^ (d + 1) ≤ (2 * (d + 1)) ^ (d + 1) * (N ^ (d + 1)) ^ d := by
  calc crossCount σ (box (d + 1) N) ^ (d + 1) ≤ (2 * (d + 1) * N ^ d) ^ (d + 1) :=
        Nat.pow_le_pow_left (crossCount_le_area hN hσ) _
    _ = (2 * (d + 1)) ^ (d + 1) * (N ^ (d + 1)) ^ d := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d (d + 1)]

/-- **THEOREM** (a sublinear count is not near a quadratic). If `0 ≤ g n`, `g n ^ (m+1) ≤ K n^{2m}`
and `|n² a − g n| ≤ B` for every `n ≥ 1`, then `a = 0`. -/
theorem sublinear_near_quadratic {m : ℕ} {a B K : ℝ} {g : ℕ → ℝ} (hg0 : ∀ n, 0 ≤ g n)
    (hg : ∀ n : ℕ, 1 ≤ n → g n ^ (m + 1) ≤ K * (n : ℝ) ^ (2 * m))
    (h : ∀ n : ℕ, 1 ≤ n → |(n : ℝ) ^ 2 * a - g n| ≤ B) : a = 0 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 1 le_rfl)
  -- `a ≥ 0`
  have ha0 : 0 ≤ a := by
    by_contra ha
    have ha : a < 0 := lt_of_not_ge ha
    obtain ⟨n, hn⟩ := exists_nat_gt (B / (-a) + 1)
    have hq : 0 ≤ B / (-a) := div_nonneg hB (by linarith)
    have hn1 : (1 : ℝ) ≤ n := by linarith
    have h1 := (abs_le.1 (h n (by exact_mod_cast hn1))).1
    have hgn := hg0 n
    have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have : B < n * (-a) := by
      have := (div_lt_iff₀ (by linarith : (0 : ℝ) < -a)).1 (by linarith : B / (-a) < n)
      linarith
    nlinarith
  by_contra ha
  have hpos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
  have hc : 0 < (a / 2) ^ (m + 1) := pow_pos (by linarith) _
  obtain ⟨n, hn⟩ := exists_nat_gt (1 + 2 * B / a + |K| / (a / 2) ^ (m + 1))
  have hq1 : 0 ≤ 2 * B / a := div_nonneg (by linarith) hpos.le
  have hq2 : 0 ≤ |K| / (a / 2) ^ (m + 1) := div_nonneg (abs_nonneg K) hc.le
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hnB : 2 * B < n * a := by
    have := (div_lt_iff₀ hpos).1 (by linarith : 2 * B / a < n)
    linarith
  have hnK : |K| < (a / 2) ^ (m + 1) * n := by
    have := (div_lt_iff₀ hc).1 (by linarith : |K| / (a / 2) ^ (m + 1) < n)
    linarith
  have h1 := (abs_le.1 (h n (by exact_mod_cast hn1))).2
  -- `g n ≥ n² a / 2`
  have hlow : (n : ℝ) ^ 2 * (a / 2) ≤ g n := by nlinarith
  have hpow : ((n : ℝ) ^ 2 * (a / 2)) ^ (m + 1) ≤ g n ^ (m + 1) :=
    pow_le_pow_left₀ (by positivity) hlow _
  have hup := hg n (by exact_mod_cast hn1)
  have hexp : ((n : ℝ) ^ 2 * (a / 2)) ^ (m + 1) =
      (a / 2) ^ (m + 1) * (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * m) := by
    rw [mul_pow, ← pow_mul, show 2 * (m + 1) = 2 + 2 * m by ring, pow_add]; ring
  have hnpos : 0 < (n : ℝ) ^ (2 * m) := pow_pos (by linarith) _
  have hK' : K ≤ |K| := le_abs_self K
  have : (a / 2) ^ (m + 1) * (n : ℝ) ^ 2 ≤ K := by
    have := hpow.trans hup
    rw [hexp] at this
    exact le_of_mul_le_mul_right (by linarith) hnpos
  have : (a / 2) ^ (m + 1) * n ≤ (a / 2) ^ (m + 1) * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hnn hc.le
  linarith

open HorizonPencil Jacobson in
/-- **THEOREM** (interior storage cannot carry the balance where anything focuses). Along a null
ray `n • k` the content crossing a pencil grows like `n²` (as `bits_smul`). Let `g n` be the links
an interior store holds after the pencil `n • k`, with the interior's law `g^{m+1} ≤ K (n²)^m`
(links `∝ content^{m/(m+1)}`, `D = m + 1`). If a `CrossSection`'s gain along the ray stays within a
bounded distance of `g`, the generator does not focus: `δA(k) = 0`. -/
theorem interior_not_balance {d : ℕ} {H : HorizonGeometry d} (C : CrossSection H)
    {k : Fin d → ℝ} (hk : IsNull k) {m : ℕ} {B K : ℝ} {g : ℕ → ℝ} (hg0 : ∀ n, 0 ≤ g n)
    (hg : ∀ n : ℕ, 1 ≤ n → g n ^ (m + 1) ≤ K * ((n : ℝ) ^ 2) ^ m)
    (hB : ∀ n : ℕ, 1 ≤ n → |C.gained ((n : ℝ) • k) - g n| ≤ B) : H.deltaA k = 0 := by
  have h : ∀ n : ℕ, 1 ≤ n → |(n : ℝ) ^ 2 * C.gained k - g n| ≤ B := by
    intro n hn
    rw [← C.gained_smul hk (by positivity : (n : ℝ) ≠ 0)]
    exact hB n hn
  have ha := sublinear_near_quadratic (m := m) (K := K) hg0
    (fun n hn => by rw [pow_mul]; exact hg n hn) h
  rw [C.gained_eq hk] at ha
  exact (mul_eq_zero.1 ha).resolve_left C.σ_pos.ne'

/-- **THEOREM** (boundary storage: links linear in content). A boundary record (no interior, one
entry per unit) that has stored `N` units in one step holds `L₀ + N` links. -/
theorem boundary_links_linear {E O E₀ : Type*} [Fintype E] [Fintype E₀] (st : Storage E O)
    (hI : st.NoInterior) {N : ℕ} (hE : EntryPerBit E E₀ (fun _ => N) 1) :
    st.links = Fintype.card E₀ + N := by
  rw [links_eq_start_add_crossed st hI hE]; simp

end

end Unification.RegistrationCore.BoundaryRecord

#print axioms Unification.RegistrationCore.BoundaryRecord.Storage.links_eq_card
#print axioms Unification.RegistrationCore.BoundaryRecord.links_eq_start_add_crossed
#print axioms Unification.RegistrationCore.BoundaryRecord.links_gain_eq_bits
#print axioms Unification.RegistrationCore.BoundaryRecord.zero_count_capacity_ge
#print axioms Unification.RegistrationCore.BoundaryRecord.zero_count_entries_ge
#print axioms Unification.RegistrationCore.BoundaryRecord.fixed_entries_unending
#print axioms Unification.RegistrationCore.BoundaryRecord.least_entries_zero_heat
#print axioms Unification.RegistrationCore.BoundaryRecord.interior_reversible
#print axioms Unification.RegistrationCore.BoundaryRecord.interior_links_pow_le
#print axioms Unification.RegistrationCore.BoundaryRecord.sublinear_near_quadratic
#print axioms Unification.RegistrationCore.BoundaryRecord.interior_not_balance
#print axioms Unification.RegistrationCore.BoundaryRecord.boundary_links_linear

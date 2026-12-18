-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceIntegral
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Shared labels and wires

A shared label gives each site in a set the same index. The other sites
have one active coordinate, fixed to zero. Wires are the two-site case.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral
variable (K : Type) [Field K] {S : Type} [Fintype S] [DecidableEq S]

namespace Raw

def port {n : ℕ} (U : Finset S) (s : S) (i : Fin n) : Fin n :=
  if s ∈ U then i else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

def shared (U : Finset S) (n : ℕ) : Raw K S :=
  ⟨fun _ => Fin n, Fin n, fun i s x => if x = port U s i then 1 else 0⟩

abbrev wire (a b : S) (n : ℕ) : Raw K S := shared K {a, b} n

end Raw

namespace Tensor

def shared (U : Finset S) (n : ℕ) : Tensor K S := ofRaw (Raw.shared K U n)

abbrev wire (a b : S) (n : ℕ) : Tensor K S := shared K {a, b} n

theorem shared_all (n : ℕ) : shared K (Finset.univ : Finset S) n = n := by
  rw [← diag_fin]
  apply ofRaw_eq
  exact Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i s x => by
    change Fin n at x i
    change (if x = Raw.port Finset.univ s i then (1 : K) else 0) = if x = i then 1 else 0
    simp [Raw.port]

theorem shared_one (U : Finset S) : shared K U 1 = 1 := by
  apply ofRaw_eq
  refine Raw.relabel (Equiv.ofUnique (Fin 1) Unit)
    (fun _ => Equiv.ofUnique (Fin 1) Unit) fun i s x => ?_
  change Fin 1 at i x
  change (if x = Raw.port U s i then (1 : K) else 0) = 1
  rw [ite_eq_left (Subsingleton.elim _ _)]

theorem shared_mul (U : Finset S) (n m : ℕ) :
    shared K U (n * m) = shared K U n * shared K U m := by
  symm
  apply ofRaw_eq
  refine Raw.relabel finProdFinEquiv (fun _ => finProdFinEquiv) fun i s x => ?_
  change Fin n × Fin m at i x
  have he : Raw.port U s (finProdFinEquiv i) =
      finProdFinEquiv (Raw.port U s i.1, Raw.port U s i.2) := by
    unfold Raw.port
    split
    · rfl
    · exact Fin.ext (by simp [finProdFinEquiv])
  change (if x.1 = Raw.port U s i.1 then (1 : K) else 0) *
      (if x.2 = Raw.port U s i.2 then 1 else 0) =
      if finProdFinEquiv x = Raw.port U s (finProdFinEquiv i) then 1 else 0
  simp only [he, Equiv.apply_eq_iff_eq, Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul]

theorem shared_mono (U : Finset S) (hU : U.Nonempty) {n m : ℕ} (h : n ≤ m) :
    shared K U n ≤ shared K U m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨s, hs⟩ := hU
  apply Raw.Restricts.pullback (fun _ (x : Fin n) => Fin.castAdd d x)
  intro x
  change S → Fin n at x
  change (∑ i : Fin n, ∏ t, if x t = Raw.port U t i then (1 : K) else 0) =
    ∑ i : Fin (n + d), ∏ t, if Fin.castAdd d (x t) = Raw.port U t i then 1 else 0
  rw [Fin.sum_univ_add, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin d))), add_zero]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro t _
    simp only [Raw.port, Fin.ext_iff]
    split <;> rfl
  · intro i _
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    simp only [Raw.port, hs, ↓reduceIte, Fin.ext_iff]
    exact ite_eq_right (by simp; omega)

theorem wire_comm (a b : S) (n : ℕ) : wire K a b n = wire K b a n := by
  unfold wire
  rw [Finset.pair_comm]

theorem wire_mono (a b : S) : Monotone (wire K a b) :=
  fun _ _ h => shared_mono K _ (by simp) h

theorem one_le_wire (a b : S) {n : ℕ} (hn : 0 < n) : 1 ≤ wire K a b n := by
  rw [← shared_one K {a, b}]
  exact wire_mono K a b hn

end Tensor
end Unification.OmegaNetworks.Compression.Spectral

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Tensor

open Raw (port)
variable (K : Type) [Field K] {S : Type} [Fintype S] [DecidableEq S]

theorem shared_subset {U V : Finset S} (h : U ⊆ V) (n : ℕ) :
    shared K U n ≤ shared K V n := by
  let L (s : S) (x y : Fin n) := if x = port U s y then (1 : K) else 0
  refine ⟨L, fun x => ?_⟩
  change S → Fin n at x
  change (∑ i : Fin n, ∏ s, if x s = port U s i then (1 : K) else 0) =
    ∑ i : Fin n, ∏ s, ∑ y, L s (x s) y * if y = port V s i then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, L]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro s _
  by_cases hs : s ∈ U
  · simp [port, hs, h hs]
  · simp [port, hs]

theorem shared_join {U V : Finset S} {c : S} (hu : c ∈ U) (hv : c ∈ V) (n : ℕ) :
    shared K (U ∪ V) n ≤ shared K U n * shared K V n := by
  let L (s : S) (x : Fin n) (y : Fin n × Fin n) :=
    if (s = c → y.1 = y.2) ∧ x = (if s ∈ U then y.1 else y.2) then (1 : K) else 0
  refine ⟨L, fun x => ?_⟩
  change S → Fin n at x
  change (∑ i : Fin n, ∏ s, if x s = port (U ∪ V) s i then (1 : K) else 0) =
    ∑ ij : Fin n × Fin n, ∏ s, ∑ y, L s (x s) y *
      ((if y.1 = port U s ij.1 then 1 else 0) * (if y.2 = port V s ij.2 then 1 else 0))
  simp only [Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single i]
  · apply Finset.prod_congr rfl
    intro s _
    by_cases e : s = c
    · subst s
      simp [L, port, hu, hv]
    · by_cases hs : s ∈ U <;> simp [L, port, hs, e]
  · intro j hj
    apply Finset.prod_eq_zero (Finset.mem_univ c)
    simp [L, port, hu, hv, hj.symm]

theorem wire_triangle (a b c : S) (n : ℕ) :
    wire K a c n ≤ wire K a b n * wire K b c n :=
  (shared_subset K (by simp [Finset.insert_subset_iff]) n).trans
    (shared_join K (c := b) (U := {a, b}) (V := {b, c}) (by simp) (by simp) n)

theorem wire_self (a : S) {n : ℕ} (hn : 0 < n) : wire K a a n = 1 := by
  apply le_antisymm _ (one_le_wire K a a hn)
  let L (s : S) (x : Fin n) (_ : Unit) :=
    if s = a ∨ x.val = 0 then (1 : K) else 0
  refine ⟨L, fun x => ?_⟩
  change S → Fin n at x
  change (∑ i : Fin n, ∏ s, if x s = port {a, a} s i then (1 : K) else 0) =
    ∑ _ : Unit, ∏ s, ∑ j : Unit, L s (x s) j * 1
  rw [Fintype.sum_eq_single (x a)]
  · simp only [Fintype.sum_unique, mul_one]
    apply Finset.prod_congr rfl
    intro s _
    by_cases hs : s = a <;> simp [L, port, hs, Fin.ext_iff]
  · intro i hi
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp [port, hi.symm]

end Unification.OmegaNetworks.Compression.Spectral.Tensor
end

/-!
# The power law for a monotone multiplicative function

On the positive integers, a multiplicative, monotone real-valued function with
`1 ≤ f n ≤ n` is a real power.  No power representation is an input.  The proof
compares `n ^ k` with two successive powers of `m`; the resulting bounded error
forces the logarithmic slopes to agree by comparison with arbitrarily large powers.
-/

namespace Unification.OmegaNetworks.States

private theorem positiveNat_map_pow
    (f : ℕ → ℝ) (hone : f 1 = 1)
    (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → f (m * n) = f m * f n)
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : f (n ^ k) = f n ^ k := by
  induction k with
  | zero => simpa using hone
  | succ k ih =>
      rw [pow_succ, hmul (n ^ k) n (Nat.one_le_pow k n (by omega)) hn,
        ih, pow_succ]

/-- Monotonicity and multiplicativity force equal logarithmic slopes.
The orientation here is useful without dividing by either logarithm. -/
theorem monotone_multiplicative_log_cross_le
    (f : ℕ → ℝ) (hone : f 1 = 1)
    (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → f (m * n) = f m * f n)
    (hmono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → f m ≤ f n)
    (hlower : ∀ n : ℕ, 1 ≤ n → 1 ≤ f n)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 < m) :
    Real.log (f n) * Real.log (m : ℝ) ≤
      Real.log (f m) * Real.log (n : ℝ) := by
  have hm1 : 1 ≤ m := hm.le
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hfn : 0 < f n := lt_of_lt_of_le zero_lt_one (hlower n hn)
  have hlogm : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast hm)
  have hlogfm : 0 ≤ Real.log (f m) := Real.log_nonneg (hlower m hm1)
  have hbounded (k : ℕ) :
      (k : ℝ) * (Real.log (f n) * Real.log (m : ℝ) -
        Real.log (f m) * Real.log (n : ℝ)) ≤
      Real.log (f m) * Real.log (m : ℝ) := by
    obtain ⟨j, hjlower, hjupper⟩ :=
      exists_nat_pow_near (Nat.one_le_pow k n (by omega)) hm
    have hpower_lower : (m : ℝ) ^ j ≤ (n : ℝ) ^ k := by
      exact_mod_cast hjlower
    have hlogs_lower : (j : ℝ) * Real.log (m : ℝ) ≤
        (k : ℝ) * Real.log (n : ℝ) := by
      simpa only [Real.log_pow] using
        Real.log_le_log (pow_pos hmR j) hpower_lower
    have hvalues : f n ^ k ≤ f m ^ (j + 1) := by
      rw [← positiveNat_map_pow f hone hmul n hn k,
        ← positiveNat_map_pow f hone hmul m hm1 (j + 1)]
      exact hmono (n ^ k) (m ^ (j + 1))
        (Nat.one_le_pow k n (by omega)) hjupper.le
    have hlogs_upper : (k : ℝ) * Real.log (f n) ≤
        ((j : ℝ) + 1) * Real.log (f m) := by
      simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using
        Real.log_le_log (pow_pos hfn k) hvalues
    have h₁ := mul_le_mul_of_nonneg_right hlogs_upper hlogm.le
    have h₂ := mul_le_mul_of_nonneg_right hlogs_lower hlogfm
    nlinarith
  by_contra hnot
  have hpositive : 0 < Real.log (f n) * Real.log (m : ℝ) -
      Real.log (f m) * Real.log (n : ℝ) := sub_pos.mpr (lt_of_not_ge hnot)
  obtain ⟨k, hk⟩ := exists_lt_nsmul hpositive
    (Real.log (f m) * Real.log (m : ℝ))
  rw [nsmul_eq_mul] at hk
  exact (not_lt_of_ge (hbounded k)) hk

/-- Every monotone multiplicative function between `1` and the identity on the
positive natural numbers has a single exponent in `[0,1]`.  There is no
restriction on its unused value at zero. -/
theorem exists_power_of_monotone_multiplicative
    (f : ℕ → ℝ)
    (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → f (m * n) = f m * f n)
    (hmono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → f m ≤ f n)
    (hbound : ∀ n : ℕ, 1 ≤ n → 1 ≤ f n ∧ f n ≤ (n : ℝ)) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ n : ℕ, 1 ≤ n → f n = (n : ℝ) ^ p := by
  have hone : f 1 = 1 := by
    have h := hbound 1 le_rfl
    exact le_antisymm (by simpa using h.2) h.1
  have hlower : ∀ n : ℕ, 1 ≤ n → 1 ≤ f n := fun n hn => (hbound n hn).1
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hf2pos : 0 < f 2 := lt_of_lt_of_le zero_lt_one (hlower 2 (by omega))
  have hf2log : 0 ≤ Real.log (f 2) := Real.log_nonneg (hlower 2 (by omega))
  have hf2upper : Real.log (f 2) ≤ Real.log (2 : ℝ) :=
    Real.log_le_log hf2pos (by simpa using (hbound 2 (by omega)).2)
  refine ⟨Real.log (f 2) / Real.log (2 : ℝ), div_nonneg hf2log hlog2.le,
    (div_le_one hlog2).2 hf2upper, ?_⟩
  intro n hn
  by_cases hn1 : n = 1
  · subst n
    simp only [Nat.cast_one, Real.one_rpow, hone]
  have hn2 : 1 < n := by omega
  have hleft := monotone_multiplicative_log_cross_le f hone hmul hmono hlower
    n 2 hn (by omega)
  have hright := monotone_multiplicative_log_cross_le f hone hmul hmono hlower
    2 n (by omega) hn2
  have hcross : Real.log (f n) * Real.log (2 : ℝ) =
      Real.log (f 2) * Real.log (n : ℝ) := by
    exact le_antisymm (by simpa using hleft) (by simpa using hright)
  have hlog : Real.log (f n) =
      Real.log (n : ℝ) * (Real.log (f 2) / Real.log (2 : ℝ)) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff hlog2.ne').2
    simpa only [mul_comm] using hcross
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hfn : 0 < f n := lt_of_lt_of_le zero_lt_one (hlower n hn)
  rw [Real.rpow_def_of_pos hnR, ← hlog, Real.exp_log hfn]

end Unification.OmegaNetworks.States

/-! # The wire pseudometric of a spectral point -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Tensor

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S]

def dist (f : Tensor K S →+* ℝ) (a b : S) : ℝ :=
  Real.log (f (wire K a b 2)) / Real.log 2

variable (f : Tensor K S →+* ℝ)

theorem dist_self (a : S) : dist f a a = 0 := by
  simp [dist, wire_self K a (n := 2) (by decide)]

theorem dist_comm (a b : S) : dist f a b = dist f b a := by
  unfold dist
  rw [wire_comm K a b]

variable (hf : Monotone f)
include hf

private theorem price_bounds (a b : S) {n : ℕ} (hn : 0 < n) :
    1 ≤ f (wire K a b n) ∧ f (wire K a b n) ≤ (n : ℝ) := by
  refine ⟨by simpa using hf (one_le_wire K a b hn), ?_⟩
  have h : wire K a b n ≤ (n : Tensor K S) := by
    rw [← shared_all K n]
    exact shared_subset K (Finset.subset_univ _) n
  simpa using hf h

theorem dist_nonneg (a b : S) : 0 ≤ dist f a b :=
  div_nonneg (Real.log_nonneg (price_bounds f hf a b (by decide)).1)
    (Real.log_nonneg (by norm_num))

theorem dist_le_one (a b : S) : dist f a b ≤ 1 := by
  have h := price_bounds f hf a b (n := 2) (by decide)
  exact (div_le_one (Real.log_pos (by norm_num))).mpr
    (Real.log_le_log (zero_lt_one.trans_le h.1) (by simpa using h.2))

theorem price_wire (a b : S) {n : ℕ} (hn : 0 < n) :
    f (wire K a b n) = (n : ℝ) ^ dist f a b := by
  obtain ⟨p, _, _, hp⟩ := States.exists_power_of_monotone_multiplicative
    (fun k => f (wire K a b k))
    (fun m n _ _ => (congrArg f (shared_mul K {a, b} m n)).trans (f.map_mul _ _))
    (fun _ _ _ h => hf (wire_mono K a b h)) (fun _ h => price_bounds f hf a b h)
  have hp2 := hp 2 (by decide)
  have hd : dist f a b = p := by
    unfold dist
    rw [hp2, Nat.cast_ofNat, Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [hd]
  exact hp n hn

theorem dist_triangle (a b c : S) : dist f a c ≤ dist f a b + dist f b c := by
  have h := hf (wire_triangle K a b c 2)
  rw [f.map_mul] at h
  simp only [price_wire f hf _ _ (n := 2) (by decide), Nat.cast_ofNat,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h

end Unification.OmegaNetworks.Compression.Spectral.Tensor
end

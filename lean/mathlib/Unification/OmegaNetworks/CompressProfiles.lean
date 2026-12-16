-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.CompressTransport

/-!
# Selecting a network by a fixed number of control bits

Multiply one factor per control word. Inactive factors evaluate at a
fixed nonzero entry and divide by that entry. An identically zero table
only needs to test the control bits.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Install.Weight

open Classical

variable {K R I : Type} [Field K] [Fintype R] [Fintype I] {m : ℕ}

def switchCost (r : ℕ) : ℕ := r + 1 + 2 ^ r * (14 * (r + 1) + localCost (r + 1) + 8 * 2 ^ r + 1)

private theorem activated (f : (I → Bool) → K) (hf : Weight K f m) (r : R → Bool) :
    Weight K (fun x : R ⊕ I → Bool => if x ∘ Sum.inl = r then f (x ∘ Sum.inr) else 1)
      (9 * Fintype.card (R ⊕ I) + localCost (Fintype.card R + 1) * Fintype.card I +
        8 * 2 ^ Fintype.card R + m) := by
  by_cases hz : ∀ x, f x = 0
  · simp only [hz]
    apply ((dense K R (fun y => if y = r then 0 else 1)).pull (Sum.inl : R → R ⊕ I)).mono
    rw [Fintype.card_sum]
    omega
  obtain ⟨x₀, h₀⟩ := not_forall.mp hz
  let g (x : R ⊕ I → Bool) := if x ∘ Sum.inl = r then x ∘ Sum.inr else x₀
  have hg : Depends g (Fintype.card R + 1) := by
    intro i
    let S := Finset.univ.image (Sum.inl : R → R ⊕ I)
    refine ⟨insert (.inr i) S, (Finset.card_insert_le ..).trans ?_, fun x y he => ?_⟩
    · exact Nat.add_le_add_right Finset.card_image_le 1
    · have h : x ∘ Sum.inl = y ∘ Sum.inl := funext fun j =>
        he _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      simp only [g, ite_apply, h, Function.comp_apply, he _ (Finset.mem_insert_self ..)]
  let k (y : R → Bool) := if y = r then 1 else (f x₀)⁻¹
  have hk := (dense K R k).pull (Sum.inl : R → R ⊕ I)
  have he (x : R ⊕ I → Bool) : (f ∘ g) x * k (x ∘ Sum.inl) =
      if x ∘ Sum.inl = r then f (x ∘ Sum.inr) else 1 := by
    by_cases h : x ∘ Sum.inl = r <;> simp [g, k, h, h₀]
  have hp := ((hg.bnet K).weight hf).mul hk
  simp only [he] at hp
  apply hp.mono
  rw [Fintype.card_sum]
  omega

/-- The cost is linear in the payload width and the largest branch cost
when the number of control bits is fixed. -/
theorem switch (f : (R → Bool) → (I → Bool) → K) (hf : ∀ r, Weight K (f r) m) :
    Weight K (fun x : R ⊕ I → Bool => f (x ∘ Sum.inl) (x ∘ Sum.inr))
      (switchCost (Fintype.card R) * (Fintype.card I + m + 1)) := by
  have h := finite_product _ (fun r => activated (f r) (hf r) r)
  simp only [Finset.prod_ite_eq, Finset.mem_univ, ite_true] at h
  apply h.mono
  simp only [switchCost, Fintype.card_sum, Fintype.card_fun, Fintype.card_bool]
  ring_nf
  omega

end Unification.OmegaNetworks.Compression.Install.Weight

namespace Unification.OmegaNetworks.Compression.Protocol.Binary

def scale (h : ℕ) : ℕ := 2 ^ h * (h + 1) ^ 3

end Unification.OmegaNetworks.Compression.Protocol.Binary

/-! # Local operators on bundles of dyadic width -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Protocol

open Classical

abbrev Lines (h : ℕ) (X : Type) := X → Fin (2 ^ h) → Bool

abbrev Frame (K X Y : Type) := ∀ h, Lines h X → Lines h Y → K

namespace Frame

variable {K X Y Z U V I : Type} [Field K]

def weight (f : Frame K X Y) (h : ℕ) (x : (X ⊕ Y) × Fin (2 ^ h) → Bool) : K :=
  f h (fun i k => x (.inl i, k)) (fun j k => x (.inr j, k))

def Fast (f : Frame K X Y) : Prop :=
  ∃ c : ℕ, ∀ h : ℕ, Install.Weight K (weight f h) (c * Binary.scale h)

def pull (f : Frame K X Y) (i : X → U) (j : Y → V) : Frame K U V :=
  fun h x y => f h (x ∘ i) (y ∘ j)

def product [Fintype I] (f : I → Frame K X Y) : Frame K X Y :=
  fun h x y => ∏ i, f i h x y

def compose [Fintype Y] (f : Frame K X Y) (g : Frame K Y Z) : Frame K X Z :=
  fun h x z => ∑ y, f h x y * g h y z

def diagonal (k : (X → Bool) → (Y → Bool) → K) : Frame K X Y :=
  fun _h x y => ∏ i, k (fun j => x j i) (fun j => y j i)

def keep (K X : Type) [Field K] : Frame K X X :=
  fun _ x y => if x = y then 1 else 0

end Frame
end Unification.OmegaNetworks.Compression.Protocol
end

/-! # Fast local maps are stable under wiring, products, and contraction -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Protocol.Frame

open Classical Install Binary

variable {K X Y Z U V I : Type} [Field K] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype U] [Fintype V] [Fintype I]

private theorem scale_ge (h : ℕ) : 2 ^ h ≤ scale h :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem Fast.pull {f : Frame K X Y} (hf : Fast f) (i : X → U) (j : Y → V) :
    Fast (f.pull i j) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨Fintype.card (U ⊕ V) + 2 * Fintype.card (X ⊕ Y) + c, fun h => ?_⟩
  apply ((hc h).pull (Prod.map (Sum.map i j) id)).mono
  simp only [Fintype.card_prod, Fintype.card_fin, add_mul, mul_assoc]
  gcongr <;> exact scale_ge h

theorem Fast.product {f : I → Frame K X Y} (hf : ∀ i, Fast (f i)) :
    Fast (product f) := by
  choose c hc using hf
  let m := Finset.univ.sup c
  refine ⟨Fintype.card (X ⊕ Y) + Fintype.card I * (5 * Fintype.card (X ⊕ Y) + m), fun h => ?_⟩
  have k (i) : Weight K (weight (f i) h) (m * scale h) :=
    (hc i h).mono (Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ i)))
  apply (Weight.finite_product _ k).mono
  simp only [Fintype.card_prod, Fintype.card_fin, add_mul, mul_assoc]
  gcongr <;> exact scale_ge h

theorem Fast.mul {f g : Frame K X Y} (hf : Fast f) (hg : Fast g) :
    Fast (fun h x y => f h x y * g h x y) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨5 * Fintype.card (X ⊕ Y) + c + d, fun h => ?_⟩
  apply ((hc h).mul (hd h)).mono
  simp only [Fintype.card_prod, Fintype.card_fin, add_mul, mul_assoc]
  gcongr
  exact scale_ge h

theorem Fast.compose {f : Frame K X Y} {g : Frame K Y Z} (hf : Fast f) (hg : Fast g) :
    Fast (f.compose g) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨10 * Fintype.card X + 12 * Fintype.card Y + 10 * Fintype.card Z + c + d, fun h => ?_⟩
  let N := Fin (2 ^ h)
  let i : (X ⊕ Y) × N → (X ⊕ Z) × N ⊕ Y × N
    | (.inl x, k) => .inl (.inl x, k)
    | (.inr y, k) => .inr (y, k)
  let j : (Y ⊕ Z) × N → (X ⊕ Z) × N ⊕ Y × N
    | (.inl y, k) => .inr (y, k)
    | (.inr z, k) => .inl (.inr z, k)
  have H := (((hc h).pull i).mul ((hd h).pull j)).sum_out
  let : DecidableEq (Y × N) := Classical.decEq _
  have e (x : (X ⊕ Z) × N → Bool) :
      (∑ y : Y × N → Bool, weight f h (Sum.elim x y ∘ i) * weight g h (Sum.elim x y ∘ j)) =
        weight (f.compose g) h x :=
    (Equiv.curry Y N Bool).sum_comp (fun y =>
      f h (fun j k => x (.inl j, k)) y * g h y (fun j k => x (.inr j, k)))
  rw [← funext e]
  apply H.mono
  simp only [N, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith only [Nat.mul_le_mul_left (10 * Fintype.card X + 12 * Fintype.card Y + 10 * Fintype.card Z)
    (scale_ge h)]

theorem fast_diagonal (k : (X → Bool) → (Y → Bool) → K) : Fast (diagonal k) := by
  let f (x : X ⊕ Y → Bool) := k (x ∘ Sum.inl) (x ∘ Sum.inr)
  refine ⟨8 * 2 ^ Fintype.card (X ⊕ Y), fun h => ?_⟩
  apply (((Weight.dense K _ f).prod h).rename (Equiv.prodComm _ _)).mono
  rw [mul_comm (2 ^ h)]
  exact Nat.mul_le_mul_left _ (scale_ge h)

theorem fast_keep (K X : Type) [Field K] [Fintype X] : Fast (keep K X) := by
  let k (x y : X → Bool) := if x = y then (1 : K) else 0
  suffices keep K X = diagonal k by rw [this]; exact fast_diagonal k
  funext h x y
  by_cases e : x = y
  · simp [keep, diagonal, k, e]
  rw [keep, ite_eq_right e]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp e
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  symm
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  exact ite_eq_right (fun he => hj (congrFun he i))

end Unification.OmegaNetworks.Compression.Protocol.Frame
end

/-! # A finite menu of masked local kernels -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Transport
open Coloring Protocol Install Classical

abbrev Profile (F : Type) (p W : ℕ) := Protocol.Frame F (Fin W ⊕ Fin W) (B p)

variable {F : Type} {p W : ℕ}

def Profile.apply (f : Profile F p W) (z : ℕ) (x y : Data W (2 ^ z)) (c : Channels p (2 ^ z)) : F :=
  f z (Sum.elim (Function.curry x) (Function.curry y)) (Function.curry c)

variable [Field F]

def Profile.mask (f : Profile F p W) (valid : Bool) (active : B p → Bool) : Profile F p W :=
  fun z x c => if valid = true ∧ ∀ j, active j ≠ true → ∀ i, c j i = false then f z x c else 0

theorem Profile.mask_fast {f : Profile F p W} (hf : Frame.Fast f) (valid : Bool) (active : B p → Bool) :
    Frame.Fast (f.mask valid active) := by
  let k (_ : Fin W ⊕ Fin W → Bool) (c : B p → Bool) : F :=
    if valid = true ∧ ∀ j, active j ≠ true → c j = false then 1 else 0
  have eq : f.mask valid active = fun z x c => Frame.diagonal k z x c * f z x c := by
    funext z x c
    simp only [Profile.mask, Frame.diagonal, k, Finset.prod_boole, Finset.mem_univ, forall_const,
      ite_mul, one_mul, zero_mul]
    congr 1
    exact propext ⟨fun h i => ⟨h.1, fun j hj => h.2 j hj i⟩,
      fun h => ⟨(h 0).1, fun j hj i => (h i).2 j hj⟩⟩
  rw [eq]
  exact (Frame.fast_diagonal k).mul hf

private abbrev dataPins (p W z : ℕ) :=
  (Fin W × Fin (2 ^ z)) ⊕ (Fin W × Fin (2 ^ z)) ⊕ (B p × Fin (2 ^ z))

private theorem apply_weight (f : Profile F p W) (z m : ℕ) (hf : Weight F (Frame.weight f z) m) :
    Weight F (fun x : dataPins p W z → Bool => f.apply z (x ∘ Sum.inl)
      (fun i => x (.inr (.inl i))) (fun i => x (.inr (.inr i)))) m := by
  let e : ((Fin W ⊕ Fin W) ⊕ B p) × Fin (2 ^ z) ≃ dataPins p W z :=
    ((Equiv.sumProdDistrib _ _ _).trans
      ((Equiv.sumProdDistrib _ _ _).sumCongr (.refl _))).trans (Equiv.sumAssoc _ _ _)
  convert hf.rename e using 1
  funext x
  unfold Profile.apply Frame.weight
  congr 1
  funext i j
  cases i <;> rfl

private theorem absorb (C z : ℕ) : C * Binary.scale z ≤ 2 ^ z * (100 + z) ^ (C + 3) := by
  rw [Binary.scale, mul_left_comm, pow_add]
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
    (Nat.pow_le_pow_left (by omega) _)

theorem profile_weight {l : ℕ} (f : B l → Profile F p W) (hf : ∀ i, Frame.Fast (f i)) :
    ∃ D : ℕ, ∀ z, Weight F (fun x : KernelPins (.addr l) p W (2 ^ z) → Bool =>
      (f ((Format.addr l).code.symm (x ∘ Sum.inl))).apply z (fun i => x (.inr (.inl i)))
        (fun i => x (.inr (.inr (.inl i)))) (fun i => x (.inr (.inr (.inr i)))))
      (2 ^ z * (100 + z) ^ D) := by
  choose c hc using hf
  let M := Finset.univ.sup c
  let C := Weight.switchCost l * (W + W + 2 ^ p + M + 1)
  refine ⟨C + 3, fun z => ?_⟩
  let g (y : (Format.addr l).pins → Bool) := f ((Format.addr l).code.symm y)
  have hw (y) : Weight F (Frame.weight (g y) z) (M * Binary.scale z) :=
    (hc _ z).mono (Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ _)))
  have net := Weight.switch _ (fun y => apply_weight (g y) z _ (hw y))
  apply net.mono
  refine le_trans ?_ (absorb C z)
  have hz : 2 ^ z ≤ Binary.scale z := Nat.le_mul_of_pos_right _ (by positivity)
  have pos := Nat.two_pow_pos z
  have hd : Fintype.card (dataPins p W z) ≤ (W + W + 2 ^ p) * Binary.scale z := by
    simp only [dataPins, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← add_mul, add_assoc]
    exact Nat.mul_le_mul_left _ hz
  unfold C
  rw [show Fintype.card (Format.addr l).pins = l from Format.width_addr l, mul_assoc]
  apply Nat.mul_le_mul_left
  rw [add_mul, add_mul, one_mul]
  omega

end Unification.OmegaNetworks.Compression.Transport
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing
open Coloring Transport
open scoped Classical

private theorem heights (τ : ℝ) (hτ : 0 < τ) :
    ∃ m : ℕ, 0 < m ∧ ∀ K : ℕ, ∀ᶠ h : ℕ in Filter.atTop,
      h / m + K ≤ h ∧ (↑(h / m + K) : ℝ) ≤ τ * h := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (2 / τ))
  have hm' : 2 < m := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hm)
  have ht : 2 ≤ (m : ℝ) * τ := ((div_lt_iff₀ hτ).mp ((le_max_right _ _).trans_lt hm)).le
  refine ⟨m, by omega, fun K => ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (K * m)] with h hh
  have he : (h / m + K) * m ≤ 2 * h := by
    rw [add_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self h m) hh
  constructor
  · have := (Nat.mul_le_mul_left (h / m + K) hm'.le).trans he
    omega
  · apply le_of_mul_le_mul_right _ (by exact_mod_cast (by omega : 0 < m) : (0 : ℝ) < m)
    have hh' : (↑(h / m + K) : ℝ) * m ≤ 2 * h := by exact_mod_cast he
    exact hh'.trans (by nlinarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg h)])

variable {F : Type} [Field F]

/-- One controller for all dyadic payload widths at a fixed height.
The table of local operators can be shared across heights. -/
structure Controller (h p l : ℕ) where
  selector : Format
  group : Port h p → ℕ
  dispatch : ((Perm h).pair selector).obj → (Controls h p (.addr l)).obj

def Controller.system {h p l W : ℕ} (c : Controller h p l)
    (table : B l → Profile F p W) (j : ℕ) : System F h p W (2 ^ j) where
  selector := c.selector
  config := .addr l
  group := c.group
  dispatch := c.dispatch
  kernel i := (table i).apply j

/-- A fixed transport bound and, for each integer height ratio, a finite
menu of fast profiles with correct dispatch at every sufficiently large height. -/
def Menus (F : Type) [Field F] : Prop :=
  ∃ C : ℕ, ∀ m : ℕ, 0 < m → ∃ p W l D K : ℕ, 4 ≤ W ∧
    ∃ table : B l → Profile F p W, (∀ i, Protocol.Frame.Fast (table i)) ∧
      ∀ᶠ h : ℕ in Filter.atTop, ∃ c : Controller h p l,
        (∀ i, (Finset.univ.filter (fun k => c.group k = i)).card ≤ 2 ^ (h / m + K)) ∧
        Cheap F (h + 1) (h + 1) ((Perm h).pair c.selector) (Controls h p (.addr l)) c.dispatch D ∧
        ∀ j, (c.system table j).Correct C

/-- Polynomial control costs and a fixed menu suffice for the local protocol.
The bound on transported width is unchanged. -/
theorem Menus.localProtocol (routes : Menus F) : LocalProtocol F := by
  obtain ⟨C, routes⟩ := routes
  refine ⟨C, fun τ hτ => ?_⟩
  obtain ⟨m, hm, cut⟩ := heights τ hτ
  obtain ⟨p, W, l, D, K, hw, table, fast, schemes⟩ := routes m hm
  obtain ⟨E, weight⟩ := profile_weight table fast
  refine ⟨p, W, max D E, hw, ?_⟩
  filter_upwards [cut (K + p + 22), schemes] with h hb hc
  obtain ⟨c, group, ⟨s, dispatch, cost⟩, correct⟩ := hc
  refine ⟨h / m + (K + p + 22), ?_, hb.1, hb.2, fun j _ => ?_⟩
  · exact (Nat.add_le_add_right (Nat.le_add_left p K) 22).trans (Nat.le_add_left ..)
  refine ⟨c.system table j, correct j, fun i => (group i).trans ?_, ⟨s, dispatch, ?_⟩, ?_⟩
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
  · exact (weight j).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..)))

end Unification.OmegaNetworks.Compression.Routing
end

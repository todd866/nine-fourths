-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.CompressInstall

/-!
# Constant tensors with no exterior bits

A single scalar records the exact tensor power. Initialization and termination
use one station each, so the installation has cost three and an empty dictionary.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression
open Assembly Coloring

variable {F : Type} {x y : Wire}

namespace Rounds

theorem Diagram.nonempty_of_exterior (G : Diagram F x y) (h : 0 < wd x + wd y) :
    Nonempty G.V := by
  by_cases hx : 0 < wd x
  · obtain ⟨p⟩ := Fintype.card_pos_iff.mp (by rw [card_slots]; exact hx)
    exact ⟨(G.src.symm (.inl p)).1⟩
  · have hy : 0 < wd y := by omega
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp (by rw [card_slots]; exact hy)
    exact ⟨(G.dst.symm (.inl p)).1⟩

private theorem zero_width_subsingleton {w : Wire} (h : wd w = 0) : Subsingleton (Val w) := by
  let : IsEmpty (slots w) := Fintype.card_eq_zero_iff.mp (by rw [card_slots, h])
  exact ⟨fun a b => (bits w).injective (funext fun p => isEmptyElim p)⟩

variable [Field F]

private theorem empty_ports_kernel {A B : Format} (ha : A.width = 0) (hb : B.width = 0) :
    Kernel F 3 ∅ A B (fun _ _ => 1) 1 := by
  intro a b i j
  have hi : Fintype.card (slots a) = 0 := (Fintype.card_congr i).symm.trans ha
  have hj : Fintype.card (slots b) = 0 := (Fintype.card_congr j).symm.trans hb
  let e : slots Wire.unit ≃ slots a := Fintype.equivOfCardEq (by simpa using hi.symm)
  let f : slots b ≃ slots Wire.unit := Fintype.equivOfCardEq (by simpa using hj)
  have hw : Wide F 3 ∅ .unit .unit (fun _ _ => 1) 1 :=
    .table _ _ _ (Nat.zero_le _) (.inl (by decide))
  exact ⟨1, le_rfl, (hw.pre (rewire_reindex e)).post (rewire_reindex f.symm)⟩

theorem scalar_installation {k : Val x → Val y → F} {d : ℕ}
    (he : wd x + wd y = 0) :
    ∃ I : Installation k d, I.u = 3 ∧ I.labels = ∅ ∧ I.cost = 3 := by
  classical
  let S : Snapshot.{1} F (copies x d) (copies y d) :=
    ⟨ULift.{1} Unit, fun _ _ _ => 1, .wire .unit, fun _ _ _ => ()⟩
  have hx : wd (copies x d) = 0 := by rw [wd_copies, show wd x = 0 by omega, mul_zero]
  have hy : wd (copies y d) = 0 := by rw [wd_copies, show wd y = 0 by omega, mul_zero]
  let : Subsingleton (Val (copies x d)) := zero_width_subsingleton hx
  let : Subsingleton (Val (copies y d)) := zero_width_subsingleton hy
  let a := (bits (copies x d)).symm (fun _ => false)
  let b := (bits (copies y d)).symm (fun _ => false)
  let z := power k d a b
  have ex : (fun s t => z * S.eval (ULift.up ()) s t) = power k d := by
    funext s t
    rw [Subsingleton.elim s a, Subsingleton.elim t b]
    exact mul_one _
  have hs : (.wire (.pair (copies x d) (copies y d)) : Format).width = 0 := by
    change Fintype.card (slots (.pair (copies x d) (copies y d))) = 0
    rw [card_slots]
    change wd (copies x d) + wd (copies y d) = 0
    omega
  have hin : Map F 3 ∅ (.wire (.pair (copies x d) (copies y d))) S.port (fun _ => ()) 1 := by
    unfold Map
    have hk : Kernel F 3 ∅ (.wire (.pair (copies x d) (copies y d))) S.port
        (fun _ _ => 1) 1 := empty_ports_kernel hs rfl
    convert hk using 1
    funext _ p
    exact ite_eq_left (@Subsingleton.elim (Val .unit) inferInstance () p)
  have run : Transforms F 3 ∅ S S 0 := Transforms.refl le_rfl S
  have stop : Finishes F 3 ∅ S 1 := ⟨fun _ => 1, empty_ports_kernel rfl rfl, fun _ _ _ => rfl⟩
  let I : Installation k d :=
    ⟨3, le_rfl, ∅, S, S, ULift.up (), z, ex, 1, 0, 1, by simpa [S] using hin,
      by simpa using run, by simpa using stop⟩
  refine ⟨I, rfl, rfl, ?_⟩
  change 1 + (0 + 1) + 4 * (d * wd y) + 1 = 3
  rw [show wd y = 0 by omega]
  simp

theorem Levels.installed_scalar {δ : ℝ} {p : Design δ} {R n T₀ m c : ℕ}
    {a b ξ : ℝ} {v : Levels p R} {k : Val x → Val y → F}
    (ok : v.Suits n T₀ a b ξ) (ha : 0 < a) (hδ : 0 < δ) (hm : 0 < m)
    (he : wd x + wd y = 0) : v.Installed n m c a k := by
  let h : ℝ := Nat.clog 2 n
  have h1 : 1 ≤ h := ok.2.1.le
  have hτ : 1 ≤ h ^ (a * δ / 6) := Real.one_le_rpow h1 (by positivity)
  have hwork : (3 : ℝ) ≤ v.work m (wd x + wd y) h a c := by
    have hb : 1 ≤ m * (v.stack + 1) * 2 ^ v.blocks := by
      exact Nat.succ_le_iff.mpr (by positivity)
    have hA : 3 ≤ v.allocation m := calc
      _ ≤ 32 := by decide
      _ ≤ _ := by
        unfold Levels.allocation
        simpa only [Nat.mul_assoc, Nat.mul_one] using Nat.mul_le_mul_left 32 hb
    have hB : 1 ≤ p.overhead ^ v.j :=
      Nat.one_le_iff_ne_zero.mpr (by have := p.overhead_large; positivity)
    have hC : 3 ≤ p.overhead ^ v.j * v.allocation m := by
      exact (by simpa using Nat.mul_le_mul hB hA : 1 * 3 ≤ p.overhead ^ v.j * v.allocation m)
    have hD : 1 ≤ h ^ (c * a) := Real.one_le_rpow h1 (by positivity)
    have hfin : 0 ≤ v.finalBudget m := by unfold Levels.finalBudget; positivity
    have hext : (0 : ℝ) ≤ (v.batch * (wd x + wd y) : ℕ) := by positivity
    unfold Levels.work
    calc
      _ ≤ ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ) := by exact_mod_cast hC
      _ ≤ ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ) * h ^ (c * a) :=
        le_mul_of_one_le_right (by positivity) hD
      _ ≤ _ := by linarith
  have hD : (3 : ℝ) ≤ p.D := by have := p.large; exact_mod_cast (show 3 ≤ p.D by omega)
  have hw : (1 : ℝ) ≤ v.finalWidth := by
    exact_mod_cast (show 1 ≤ v.finalWidth from (Nat.one_le_iff_ne_zero.mpr (by unfold Levels.finalWidth; positivity)))
  obtain ⟨I, hu, hl, hc⟩ := scalar_installation (k:=k) (d:=v.batch) he
  refine ⟨I, by simp [hl], ?_, ?_⟩
  · simpa only [hc, Nat.cast_ofNat] using
      hwork.trans (le_mul_of_one_le_left (by linarith : 0 ≤ v.work m (wd x + wd y) h a c) hτ)
  · have h' : 3 ≤ (p.D : ℝ) * v.finalWidth :=
      hD.trans (le_mul_of_one_le_right (by positivity) hw)
    simpa only [hu, Nat.cast_ofNat] using
      h'.trans (le_mul_of_one_le_left (by positivity) hτ)

end Rounds
end Unification.OmegaNetworks.Compression
end

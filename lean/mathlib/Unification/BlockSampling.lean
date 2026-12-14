import Unification.MeanDimensionRecords
import Unification.CubeDynamics
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Packing consecutive ticks into a single observation

Block j reads the ticks from j k through j k + k − 1. Within each
block the d channels of one tick occupy consecutive positions. For
positive k, Euclidean division places every integer tick in exactly
one block, including the ticks before zero.
-/

namespace Unification.ChannelBound

def blockRead (k d : ℕ) (j : ℤ) (x : CubeRecord d) : Fin (k*d) → ℝ :=
  fun z =>
    let p := (finProdFinEquiv (m := k) (n := d)).symm z
    (x (j * k + p.1.val) p.2).val

theorem blockRead_pair (k d : ℕ) (j : ℤ) (x : CubeRecord d) (r : Fin k) (i : Fin d) :
    blockRead k d j x (finProdFinEquiv (r, i)) = (x (j * k + r.val) i).val := by
  simp only [blockRead, Equiv.symm_apply_apply]

theorem blockRead_continuous (k d : ℕ) (j : ℤ) : Continuous (blockRead k d j) := by
  apply continuous_pi
  intro z
  obtain ⟨⟨r, i⟩, rfl⟩ := (finProdFinEquiv (m := k) (n := d)).surjective z
  simp only [blockRead_pair]
  exact ((continuous_apply i).comp (continuous_apply (j * k + r.val))).subtype_val

theorem blockRead_step (k d : ℕ) (j : ℤ) (x : CubeRecord d) :
    blockRead k d j ((cubeShift d)^[k] x) = blockRead k d (j+1) x := by
  funext z
  obtain ⟨⟨r, i⟩, rfl⟩ := (finProdFinEquiv (m := k) (n := d)).surjective z
  let R (t : ℤ) (v : CubeRecord d) (a : Fin d) := (v t a).val
  have h : (j+1) * (k : ℤ) + r.val = j * k + r.val + k := by
    rw [add_mul, one_mul, add_right_comm]
  rw [blockRead_pair, blockRead_pair, h]
  exact congrFun (reading_iterate (T := cubeShift d) (R := R)
    (fun _ _ => rfl) (j * k + r.val) k x) i

theorem blockRead_faithful {k d : ℕ} (hk : 0 < k) {x y : CubeRecord d}
    (h : ∀ j, blockRead k d j x = blockRead k d j y) : x = y := by
  funext t i
  have hp : (0 : ℤ) < k := by exact_mod_cast hk
  have hz := Int.emod_nonneg t hp.ne'
  let r : Fin k := ⟨(t % k).toNat, (Int.toNat_lt hz).mpr (Int.emod_lt_of_pos t hp)⟩
  have ht : t / k * k + (r.val : ℤ) = t := by
    rw [show (r.val : ℤ) = t % k from Int.toNat_of_nonneg hz, Int.ediv_mul_add_emod]
  have he := congrFun (h (t / k)) (finProdFinEquiv (r, i))
  rw [blockRead_pair, blockRead_pair, ht] at he
  exact Subtype.ext he

end Unification.ChannelBound

#print axioms Unification.ChannelBound.blockRead_pair
#print axioms Unification.ChannelBound.blockRead_continuous
#print axioms Unification.ChannelBound.blockRead_step
#print axioms Unification.ChannelBound.blockRead_faithful

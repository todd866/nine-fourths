import Chapters.S10_QuantumHorizonBridge

/-!
# Domain Bridge: Metric-Graph Coupling and Differential Horizon Area

Binds per-site tick counts from `S5.LocalAnchorNetwork` and the temperature-independent
Bekenstein–Hawking–Jacobson area quantum `S10.bekenstein_jacobson_area_per_bit` to a finite
weighted metric graph:

1. **`WeightedMetricGraph`:** symmetric positive-definite edge-distance structure on network sites.
2. **`siteAreaFloor`:** temperature-independent horizon area floor
   `4 ln 2 · ħ G_N · (ticks · b)` with `G_N = 1/(4ħη)`.
3. **`siteAreaFloor_strictMono_ticks`:** strictly more local ticks force strictly larger area shift.
4. **`siteAreaFloor_le_of_clausius`:** couples `LocalAnchorNetwork.localHeatFloor` directly to
   Jacobson's Clausius law, canceling Unruh temperature identically.
5. **`metric_graph_differential_area_gradient`:** explicit 2-vertex weighted metric graph
   (`dist false true = 1 > 0`) exhibiting `0` area shift at the silent node and strictly positive
   area shift at the ticking node while the global dilated network carries an intrinsic forward arrow.

All proofs use only Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Domains.MetricGraphGravity

open DimensionalUnification.S0 DimensionalUnification.S3 DimensionalUnification.S4
open DimensionalUnification.S5 DimensionalUnification.S10

/-- Symmetric positive-definite distance structure over a network of sites. -/
structure WeightedMetricGraph (V : Type*) where
  dist : V → V → ℝ
  dist_self : ∀ v : V, dist v v = 0
  dist_symm : ∀ u v : V, dist u v = dist v u
  dist_pos_of_ne : ∀ u v : V, u ≠ v → 0 < dist u v

/-- Temperature-independent horizon area floor required by `ticks` switches of width `b`. -/
noncomputable def siteAreaFloor (ħ η : ℝ) (b ticks : ℕ) : ℝ :=
  let G_N : ℝ := 1 / (4 * ħ * η)
  (4 * Real.log 2) * (ħ * G_N) * ((ticks * b : ℕ) : ℝ)

/-- More local ticks strictly increase the minimum horizon area shift. -/
theorem siteAreaFloor_strictMono_ticks {ħ η : ℝ} {b t₁ t₂ : ℕ}
    (hħ : 0 < ħ) (hη : 0 < η) (hb : 1 ≤ b) (ht : t₁ < t₂) :
    siteAreaFloor ħ η b t₁ < siteAreaFloor ħ η b t₂ := by
  unfold siteAreaFloor
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoeff : (4 * Real.log 2) * (ħ * (1 / (4 * ħ * η))) = Real.log 2 / η := by
    field_simp [hħ.ne', hη.ne']
  simp only [hcoeff]
  have hprod : t₁ * b < t₂ * b := Nat.mul_lt_mul_of_pos_right ht hb
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hprod) (div_pos hlog2 hη)

/-- Combining a site's local Landauer heat floor with Jacobson's Clausius law bounds its horizon
area shift independently of bath temperature. -/
theorem siteAreaFloor_le_of_clausius {Site : Type*} {A W Drive : Site → Type*}
    [∀ p, DecidableEq (A p)]
    (N : LocalAnchorNetwork Site A W Drive)
    (bath : ThermalBath) (cfg : LocalAnchorNetwork.Config A W)
    (p : Site) (t b : ℕ) {ħ η δQ δA : ℝ}
    (hħ : 0 < ħ) (hη : 0 < η) (htb : 1 ≤ N.localTickCount cfg p t * b)
    (hheat : N.localHeatFloor bath b cfg p t ≤ δQ)
    (hclausius : δQ = bath.kT * η * δA) :
    siteAreaFloor ħ η b (N.localTickCount cfg p t) ≤ δA := by
  have hland : ((N.localTickCount cfg p t * b : ℕ) : ℝ) * (bath.kT * Real.log 2) ≤ δQ := by
    unfold LocalAnchorNetwork.localHeatFloor at hheat
    push_cast
    linarith
  exact (bekenstein_jacobson_area_per_bit (bath := bath)
    (b := N.localTickCount cfg p t * b) hħ hη htb hland hclausius).1

/-- **Two-site metric-graph differential horizon gradient:** a unit-distance graph coupled to
delay-period anchor clocks (`0` vs `2`) yields strictly separated site horizon area floors at the
same metatime step `t = 1` (`0 < area(false)`), while preserving a global intrinsic forward arrow. -/
theorem metric_graph_differential_area_gradient {bath : ThermalBath} {ħ η : ℝ} {b : ℕ}
    (hħ : 0 < ħ) (hη : 0 < η) (hb : 1 ≤ b) :
    let G : WeightedMetricGraph Bool :=
      { dist := fun u v => if u = v then 0 else 1
        dist_self := fun v => by simp
        dist_symm := fun u v => by cases u <;> cases v <;> simp
        dist_pos_of_ne := fun u v h => by simp [h] }
    let A : Bool → Type := fun _ => Bool
    let W : Bool → Type := fun p => if p then Fin 5 else Fin 3
    let N : LocalAnchorNetwork Bool A W W :=
      { machine := fun p => by
          cases p
          · exact programmableDelayMachine 0
          · exact programmableDelayMachine 2 }
    let cfg : LocalAnchorNetwork.Config A W :=
      fun p => by
        cases p
        · exact (false, (0 : Fin 3))
        · exact (false, (0 : Fin 5))
    G.dist false true = 1 ∧
    0 < G.dist false true ∧
    siteAreaFloor ħ η b (N.localTickCount cfg true 1) = 0 ∧
    siteAreaFloor ħ η b (N.localTickCount cfg true 1) <
      siteAreaFloor ħ η b (N.localTickCount cfg false 1) ∧
    N.dilatedWhole.HasIntrinsicForwardArrow := by
  let A : Bool → Type := fun _ => Bool
  let W : Bool → Type := fun p => if p then Fin 5 else Fin 3
  let N : LocalAnchorNetwork Bool A W W :=
    { machine := fun p => by
        cases p
        · exact programmableDelayMachine 0
        · exact programmableDelayMachine 2 }
  let cfg : LocalAnchorNetwork.Config A W :=
    fun p => by
      cases p
      · exact (false, (0 : Fin 3))
      · exact (false, (0 : Fin 5))
  have hnet := local_network_differential_proper_time (bath := bath) hb
  have ht0 : N.localTickCount cfg false 1 = 1 := hnet.1
  have ht1 : N.localTickCount cfg true 1 = 0 := hnet.2.1
  have hzero : siteAreaFloor ħ η b (N.localTickCount cfg true 1) = 0 := by
    rw [ht1]
    simp [siteAreaFloor]
  have hlt : siteAreaFloor ħ η b (N.localTickCount cfg true 1) <
      siteAreaFloor ħ η b (N.localTickCount cfg false 1) :=
    siteAreaFloor_strictMono_ticks hħ hη hb (by rw [ht1, ht0]; decide)
  exact ⟨by simp, by simp, hzero, hlt, hnet.2.2.2⟩

end Domains.MetricGraphGravity

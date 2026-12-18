-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceRoutes
import Unification.OmegaNetworks.PriceCompatible

/-! # A shared price gives a fixed menu of routing operators -/

namespace Unification.OmegaNetworks.Compression.Routing
open Coloring Transport
open scoped Classical

variable {F : Type} [Field F] [Finite F]

/-- Choose the palette and the dispatch exponent before the height.
The same controller handles every payload width at that height. -/
theorem menus_of_shared_price (hs : Prices.SharedPrice (AlgebraicClosure F)) : Menus F := by
  refine ⟨4812, fun m hm => ?_⟩
  obtain ⟨T⟩ := routes_of_shared_price (F := F) hs (m + 1) (by omega)
  obtain ⟨s⟩ := T.params.rig
  obtain ⟨P⟩ := Rig.palette T s (Rig.compatible T s)
  obtain ⟨d, k, hd⟩ := (s.program_local P.local_key).dispatch (T := T) s.bank.hop
  refine ⟨s.p, s.clock.width, P.l, d, T.overhead + s.p, s.clock.wide, P.table, P.fast, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop k, Filter.eventually_ge_atTop (2 * T.overhead)]
    with h hk hh
  obtain ⟨f, hf, he⟩ := hd h hk
  let b := h / (m + 1) + T.overhead
  have small : h / (m + 1) ≤ h / 2 := Nat.div_le_div_left (by omega) (by decide)
  have le : h / (m + 1) ≤ h / m := Nat.div_le_div_left (by omega) hm
  obtain ⟨g, hg, hg'⟩ := T.portGroup h b s.p le_rfl (by unfold b; omega)
    (s.bank.generator T.params.unit)
  let engine : Rig.Engine T s P h := ⟨f, g, he, hg'⟩
  refine ⟨⟨Rig.Selectors T s h, g, f⟩, fun i => ?_, hf, fun j => engine.correct j⟩
  exact (hg i).trans (Nat.pow_le_pow_right (by decide) (by unfold b; omega))

/-- A strict saving gives a routing menu over the ground field. -/
theorem menus_of_saving (saving : Circuit.omega F < 9 / 4) : Menus F :=
  menus_of_shared_price (Prices.sharedPrice_of_saving saving)

end Unification.OmegaNetworks.Compression.Routing

-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceRecoveryRun

open Unification.OmegaNetworks.Compression.Rounds

/-! # Local controller widths with the full border retained -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Assembly History Packing Case Coloring Window
variable {κ : Type} [Field κ] (Q : Gadget κ) (Δ C d B : ℕ)
local notation "I" => Case κ Q.b d B
local notation "E" => e Δ B

theorem seat_factor : Short (fun i : I => 2 ^ (i.n + i.T.scheme.e)) :=
  tiles.short.exp_add spans.short

theorem radius_factor : Short (fun i : I => 2 ^ (Tile.radius i.T.scheme.d)) :=
  (short_const (2 ^ (Tile.radius d))).mono fun i =>
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.add_le_add_right i.h.degree 1))

theorem mask_factor : Short (fun i : I => 2 ^ (Tile.radius i.T.scheme.d + (i.n + 1))) :=
  (radius_factor Q d B).exp_add (child_factor Q d B).short

theorem outgoing : Short (fun i : I => (Window.Outgoing i.T.scheme).width) :=
  Width.vec spans.short (Width.pair Width.bit
    (Width.pair (Width.addr Case.slots.short.of_exp) (Width.addr spans.short.of_exp)))

theorem source_bound : Short (fun i : I => (i.T.Source i.a (b Q)).width) := by
  have hn : Short (fun i : I => 2 ^ i.n) := tiles.short
  have hw := Width.addr (child_factor Q d B).short.of_exp
  have occ := Width.pair hw (outgoing Q d B)
  have mat := Width.pair (Width.vec hn Width.bit)
    (Width.pair (Width.vec hn occ) (Width.vec hn (Width.vec Case.slots.short hw)))
  exact Width.pair (Width.vec hn (Width.addr Case.bits))
    (Width.pair (Width.vec (seat_factor Q d B) (Width.addr (short_const (b Q)))) mat)

theorem count_bound : Short (fun i : I => (i.T.WithCount i.a (b Q)).width) :=
  Width.pair (source_bound Q d B) (Width.vec tiles.short (Width.addr counters))

theorem pollRow_bound : Short (fun i : I => (i.T.PollRow i.a (b Q)).width) :=
  Width.pair Width.bit (source_bound Q d B)

theorem side_bound : Short (fun i : I => (Side.Input (i.n + i.T.scheme.e) (b Q)).width) :=
  Width.vec (seat_factor Q d B) (short_const (Side.Entry (b Q)).width)

theorem supplement_bound : Short (fun i : I => (i.A.Supplement i.a E).width) := by
  have a : Short (fun i : I => i.T.scheme.k) := (short_const 0).mono fun i => (i.h.single).le
  have p := Width.pair Width.bit (Width.pair (Width.addr (hop_factor Q d B).short.of_exp)
    (Width.pair (Width.addr levels.short) (Width.pair (Width.addr a) (Width.addr spans.short.of_exp))))
  have f : Short (fun i : I => i.A.pointer.width) :=
    Width.pair Width.bit (Width.pair (Width.addr levels.short) (Width.addr stations.short.of_exp))
  exact Width.pair (Width.vec (short_const (2 ^ 0)) (Width.vec (short_const (2 ^ E)) p))
    (Width.vec (place_factor Q d B).short f)

abbrev label (i : I) := i.T.Label i.a Δ C (menu Q d B i) E
  (cap (Q.extend i.F) i.A i.v i.positive i.z Δ B) (meter i.L i.z Δ B) (i.A.Supplement i.a E)

theorem label_bound : Short (fun i : I => (label Q Δ C d B i).width) :=
  Width.pair (Width.addr (child_bound Q Δ C d B).bits)
    (Width.pair (Width.addr (meter_bound Q Δ d B).short) (supplement_bound Q Δ d B))

theorem mask_bound : Short (fun i : I => (Tile.mask i.T.scheme.d i.n (i.T.degree i.a Δ C)).width) :=
  Width.vec (mask_factor Q d B) (Width.vec (child_slots Q Δ C d B).short (Width.vec (mask_factor Q d B) Width.bit))

theorem walk_bound : Short (fun i : I => (Walks 8 i.T.scheme.d (i.T.WithCount i.a (b Q))).width) :=
  Width.vec (radius_factor Q d B) (count_bound Q d B)

theorem word_bound : Short (fun i : I => (Tile.word i.T.scheme.d i.a i.n
    (i.T.degree i.a Δ C) (i.T.WithCount i.a (b Q))).width) :=
  Width.pair Width.bit (Width.pair Width.bit (Width.pair (Width.addr groups.short)
    (Width.pair (Width.addr (child_factor Q d B).short.of_exp)
      (Width.pair (mask_bound Q Δ C d B) (walk_bound Q d B)))))

theorem path_factor : Short (fun i : I => 2 ^ ((i.T.scheme.d + 1) * i.n)) := by
  refine (tiles.short.pow (d + 1)).mono fun i => ?_
  rw [← pow_mul, mul_comm i.n]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.succ_le_succ i.h.degree))

theorem tableWidth_bound : Short (fun i : I => i.T.tableWidth) := Case.bits.add (outgoing Q d B)

theorem patch_bound : Short (fun i : I => (Group.Patch ((i.T.scheme.d + 1) * i.n) i.n i.T.count).width) := by
  have hp := path_factor Q d B
  refine ((short_const 1).add (hp.mul ((hp.mul (short_const 2)).add (tiles.short.mul counters)))).mono fun i => ?_
  rw [Group.width_patch]

theorem groupLabels_bound : Short (fun i : I => (Group.Labels i.n).width) :=
  Width.vec tiles.short (Width.addr (child_factor Q d B).short.of_exp)

theorem groupArity_bound : Short (fun i : I => Group.arity ((i.T.scheme.d + 1) * i.n) i.n i.T.count) := by
  have hn : Short (fun i : I => 2 ^ i.n) := tiles.short
  have hs : Short (fun i : I => (Group.Summary i.n).width) :=
    (hn.mul (hn.of_exp.add (hn.mul (child_factor Q d B).short.of_exp))).mono fun i => by rw [Group.width_summary]
  exact (((patch_bound Q d B).add hs).add hn.of_exp).add (groupLabels_bound Q d B)

theorem colors_bound : Short (fun i : I => (i.T.Colors i.a).width) := Width.vec tiles.short Width.bit

theorem vote_bound : Short (fun i : I => (i.T.Vote i.a).width) :=
  Width.vec (child_factor Q d B).short (Width.addr ((seat_factor Q d B).of_exp.add (short_const 1)))

theorem arity_bound : Short (fun i : I => arity (Q.extend i.F) i.A i.L i.v i.positive i.z Δ C B i.r) := by
  have h := child_bound Q Δ C d B
  have g := (((tableWidth_bound Q d B).add (groupArity_bound Q d B)).add
    ((child_factor Q d B).short.of_exp.add (colors_bound Q d B))).add ((pollRow_bound Q d B).add (vote_bound Q d B))
  have mark := (pollRow_bound Q d B).add (side_bound Q d B)
  have issue := (word_bound Q Δ C d B).add (label_bound Q Δ C d B)
  have back := (fresh_bound Q Δ C d B).rebuildWidth (place_factor Q d B).short (hop_factor Q d B).short
  exact ((((g.add mark).add issue).add ((short_const 2).mul h.bits)).add back)

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Controller arrays indexed by parent groups and expanded hosts -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Assembly Packing Case Coloring Window
variable {κ : Type} [Field κ] (Q : Gadget κ) (Δ C d B : ℕ)
local notation "I" => Case κ Q.b d B

theorem original : Cost (fun i : I => i.T.format.width) := Case.Child.parent.format
theorem attached : Cost (fun i : I => i.A.format.width) := Case.Child.parent.attached Case.labels

theorem expanded {f : I → ℕ} (h : Row f) : Cost (fun i : I => 2 ^ (i.T.size i.a) * f i) :=
  h.expand (child_factor Q d B).short.block

theorem grouped {A : I → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : I => (Fmt.groups i.m i.T.scheme.d i.a (A i)).width) :=
  Case.Child.parent.bank (h.block.groups.mono (fun _ => (Format.width_vec ..).le))

theorem counted_bound : Cost (fun i : I => (i.T.Counted i.a (b Q)).width) := grouped Q d B (count_bound Q d B)

theorem poll_bound : Cost (fun i : I => (i.T.Poll i.a (b Q)).width) :=
  Width.pack (original Q d B) (grouped Q d B (source_bound Q d B))

theorem seats_bound : Cost (fun i : I => Fintype.card (i.T.Slots i.a)) := by
  refine (seat_factor Q d B).block.groups.hosts.mono fun i => ?_
  rw [Fintype.card_congr (i.T.seatIndex i.a).symm, Fintype.card_fin, pow_add, pow_add, mul_assoc]

theorem seats_width (Z : Format) :
    Cost (fun i : I => (Fmt.pi (fun _ : i.T.Slots i.a => Z)).width) := by
  refine ((seats_bound Q d B).mul (block_const Z.width)).mono fun i => ?_
  simp only [Fmt.width_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul, le_refl]

theorem candidate_bound : Cost (fun i : I => (i.T.Candidate i.a (b Q)).width) :=
  seats_width Q d B (.addr (b Q))

theorem groups_cost {f : I → ℕ} (hf : Short f) : Cost (fun i : I => 2 ^ (i.m + i.a) * f i) := by
  simpa only [pow_add, mul_assoc] using hf.block.groups.hosts

theorem groups_width {A : I → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : I => (Format.vec (i.m + i.a) (A i)).width) :=
  (groups_cost Q d B h).mono fun _ => (Format.width_vec ..).le

theorem status_bound : Cost (fun i : I => (i.T.Status i.a).width) :=
  (expanded Q d B (long_const Format.bit.width).row).mono fun _ => (Format.width_vec ..).le

theorem graph_bound : Cost (fun i : I => (i.T.Graph i.a Δ C).width) := by
  have h := child_bound Q Δ C d B
  exact h.vector (Width.many h.neighbors (Long.row (Width.addr h.address)))

theorem header_bound : Cost (fun i : I => (i.T.ChildHeader i.a Δ C).width) := by
  have h := child_bound Q Δ C d B
  have s : Short (fun _ : I => (Format.bit.pair .bit).width) := short_const _
  exact h.vector (Short.long (Width.pair s (Width.vec h.neighbors s))).row

theorem raw_bound : Cost (fun i : I => (i.T.Raw i.a (b Q) Δ C).width) :=
  Width.pack (status_bound Q d B) (Width.pack (long_const Format.bit.width).row.cost
    (Width.pack (graph_bound Q Δ C d B) (counted_bound Q d B)))

theorem headed_bound : Cost (fun i : I => (i.T.Headed i.a (b Q) Δ C).width) :=
  Width.pack (raw_bound Q Δ C d B) (header_bound Q Δ C d B)

theorem parcel_bound : Row (fun i : I => BatchDescent.Beat.parcel i.T i.r) := by
  have flags : Short (fun i : I => (Group.Flags i.T.scheme.d).width) :=
    Width.vec Case.slots.short (Width.pair Width.bit Width.bit)
  have count : Short (fun i : I => (Format.vec i.n (.addr i.T.count)).width) :=
    Width.vec tiles.short (Width.addr counters)
  exact Width.pack Width.bit.long.row (Width.pack flags.long.row
    (count.block.groups.mono (fun _ => (Format.width_vec ..).le)))

theorem groupInput_bound : Cost (fun i : I => (i.T.groupInput i.a).width) :=
  Case.Child.parent.bank (parcel_bound Q d B)

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Layout and header construction with both core and full graph masks -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Assembly Packing Case Coloring

variable {κ : Type} [Field κ] (P : Gadget κ) (Δ C d B : ℕ)
local notation "I" => Case κ P.b d B

private theorem childInput_bound : Cost (fun i : I => (Child.Input i.m i.T.scheme.d).width) := by
  have hd : Long (fun i : I => 2 ^ i.T.scheme.d) := Case.slots.short.long
  refine (Mixed.long Case.m (hd.mul ((long_const 1).add hosts))).mono fun i => ?_
  simp only [Child.Input, Format.width_vec, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]

private theorem nav_bound {q : I → ℕ} (h : Short (fun i => 2 ^ (q i))) :
    Cost (fun i : I => i.T.navCost i.a (q i)) := by
  have bits := ((long_const 100).add ((hosts.add (child_factor P d B).short.long.of_exp).add h.long)).pow 201
  exact (((original P d B).add ((groupInput_bound P d B).scale 3)).add
    ((childInput_bound P d B).scale 68)).add (expanded P d B (Long.row bits))

private theorem childCost_bound : Cost (fun i : I => i.T.childCost i.a Δ C) := by
  have h := original P d B
  have s := h.add ((status_bound P d B).scale 34)
  exact (((h.scale 5).add s).add (nav_bound P d B (child_slots P Δ C d B).short)).scale 4

private theorem headerCost_bound : Cost (fun i : I => i.T.headerCost i.a Δ C) := by
  have h := original P d B
  have s := status_bound P d B
  have p := (child_slots P Δ C d B).short
  have q : Short (fun i : I => 2 ^ (Child.nextWidth i.n Δ i.T.scheme.d)) := by
    refine (short_const (2 ^ maxDegree Δ d)).mono fun i => ?_
    refine Nat.pow_le_pow_right (by decide) ?_
    exact Nat.mul_le_mul_right 3 (Nat.add_le_add_right (Nat.add_le_add i.h.degree (min_le_right ..)) 1)
  have bits := ((long_const 100).add (((hosts.add (child_factor P d B).short.long.of_exp).add p.long).add q.long)).pow 16
  have flags : Cost (fun i : I => (Format.vec (i.T.size i.a)
      (.vec (i.T.degree i.a Δ C) .bit)).width) := by
    refine (expanded P d B p.long.row).mono fun i => ?_
    rw [Format.width_vec, Format.width_vec, Format.width_bit, mul_one]
  have h₁ := ((h.scale 5).add (h.add (s.scale 34))).add (h.add (s.scale 2))
  have h₂ := (((h.scale 5).add (nav_bound P d B p)).add (nav_bound P d B q)).add (expanded P d B (Long.row bits))
  have h₃ := (Width.pack (Width.pack s s) flags).add ((header_bound P Δ C d B).scale 34)
  exact (((h.scale 5).add h₁).add h₂).add h₃

private theorem entries_bound : Cost (fun i : I => (i.T.Entries i.a (b P)).width) :=
  seats_width P d B (Side.Entry (b P))

private theorem markCost_bound : Cost (fun i : I => i.T.markCost i.a (b P)) := by
  have p := pollRow_bound P d B
  have s := side_bound P d B
  have x := ((poll_bound P d B).add ((groups_width P d B p).scale 2)).scale 4
  have y := groups_cost P d B (((short_const 1).add p).add s)
  have z := ((groups_width P d B s).add ((entries_bound P d B).scale 2)).scale 4
  exact (x.add y).add z

private theorem layoutCost_bound : Cost (fun i : I => i.T.layoutCost i.a (b P) (BatchDescent.Beat.profile P)) := by
  have hc := seats_bound P d B
  have h : Cost (fun i : I => 2 ^ (i.m + i.a + (i.n + i.T.scheme.e))) := by
    refine hc.mono fun i => ?_
    rw [Fintype.card_congr (i.T.seatIndex i.a).symm, Fintype.card_fin]
  have g : Cost (fun i : I => (Side.Input (i.m + i.a + (i.n + i.T.scheme.e)) (b P)).width) :=
    (h.mul (block_const (Side.Entry (b P)).width)).mono fun _ => (Format.width_vec ..).le
  have mark := (markCost_bound P d B).add (hc.mul (block_const (Branches.charge (b P))))
  exact (mark.add (((entries_bound P d B).add (g.scale 2)).scale 4)).add
    ((h.mul (block_const ((100 + BatchDescent.Beat.profile P) ^ 8))).scale 4)

private theorem rawCost_bound : Cost (fun i : I =>
    i.T.rawCost i.a (b P) Δ C (BatchDescent.Beat.profile P)) := by
  have p := poll_bound P d B
  have c := counted_bound P d B
  have hb : Cost (fun _ : I => Format.bit.width) := (long_const _).row.cost
  have copies := Width.pack (original P d B) (Width.pack p p)
  have fields := Width.pack (Width.pack (status_bound P d B) (graph_bound P Δ C d B)) (Width.pack hb c)
  have x := (p.add (copies.scale 2)).scale 4
  have y := (childCost_bound P Δ C d B).add ((layoutCost_bound P d B).add ((p.add (c.scale 2)).scale 4))
  exact (x.add y).add ((fields.add ((raw_bound P Δ C d B).scale 2)).scale 4)

theorem headedCost_bound : Cost (fun i : I => i.T.headedCost i.a (b P) Δ C (BatchDescent.Beat.profile P)) := by
  have p := poll_bound P d B
  have x := (p.add ((Width.pack p (original P d B)).scale 2)).scale 4
  exact x.add ((rawCost_bound P Δ C d B).add ((headerCost_bound P Δ C d B).scale 4))

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Cost of the common grouping and voting circuits over an extension field -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Assembly Packing Case Coloring

variable {κ : Type} [Field κ] (Q : Gadget κ) (Δ C d B : ℕ)
local notation "I" => Case κ Q.b d B

private theorem labels_bound_row : Row (fun i : I => BatchDescent.Beat.labels i.T i.r) :=
  (groupLabels_bound Q d B).block.groups.mono fun _ => (Format.width_vec ..).le

private theorem fields_bound : Cost (fun i : I => (Window.Fields i.T.scheme i.a i.n (b Q)).width) :=
  Width.pack Child.parent.scheme (Width.pack (Child.parent.vector (labels_bound_row Q d B))
    (Width.pack (colors_bound Q d B).long.row.cost (candidate_bound Q d B)))

private theorem patchCost_bound : Cost (fun i : I =>
    let v := BatchDescent.Beat.parcel i.T i.r
    Group.patchCost i.m i.T.scheme.d i.a i.n i.T.count v (i.p.fee (i.m + (i.T.scheme.d + 1) * i.n) v)) := by
  have hp := path_factor Q d B
  have v := parcel_bound Q d B
  have patches := groups_width Q d B (patch_bound Q d B)
  have loads := Child.parent.vector (Width.many hp v)
  have cost := Mixed.long Case.m (((long_const 100).add (hosts.add hp.long)).pow 220)
  exact (((((groupInput_bound Q d B).add patches).add loads).add cost).scale 1000).add (Child.parent.gather hp v)

private theorem election_bound {c w : I → ℕ} (hc : Short (fun i => 2 ^ c i)) (hw : Short w) :
    Cost (fun i : I => 2 ^ c i * (2 ^ (i.m + i.a) * (100 + w i) ^ 5 + (100 + (c i + (w i + (i.m + i.a)))) ^ 42)) := by
  have a := groups_cost Q d B (((short_const 100).add hw).pow 5)
  have j : Long (fun i : I => i.m + i.a) := hosts.add Case.groups.short.long
  have g := ((long_const 100).add (hc.long.of_exp.add (hw.long.add j))).pow 42
  exact (a.add (Long.row g).cost).left hc.block

private theorem groupCost_bound :
    Cost (fun i : I => Group.cost (i.m + i.a) ((i.T.scheme.d + 1) * i.n) i.n i.T.count) := by
  have hn : Short (fun i : I => 2 ^ i.n) := tiles.short
  exact ((groups_cost Q d B ((short_const 1).add (groupArity_bound Q d B))).scale 100).add
    ((election_bound Q d B hn hn.of_exp).scale 4)

private theorem light_bound : Cost (fun i : I => i.T.lightCost i.a (b Q)) := by
  have hc := (colors_bound Q d B).long.row.cost
  have hv := vote_bound Q d B
  have hr := pollRow_bound Q d B
  have hp := poll_bound Q d B
  have polls := groups_width Q d B hr
  have votes := groups_width Q d B hv
  have ht := groups_cost Q d B (((short_const 1).add hr).add hv)
  have field := (child_factor Q d B).short
  have he := election_bound Q d B field ((seat_factor Q d B).of_exp.add (short_const 1))
  have cost := (((hp.add (polls.scale 2)).scale 4).add ht).add (((votes.scale 3).add he).scale 4)
  have hdr := (cost.add (long_const 1).row.cost).add (Long.row field.long.of_exp).cost
  exact (hdr.add hc).add ((Width.pack hp hc).scale 40)

private theorem prepareCost_bound : Cost (fun i : I => prepareCost (Q.extend i.F) i.T i.r i.p) := by
  have hr := Width.pack (original Q d B) (candidate_bound Q d B)
  have hf := fields_bound Q d B
  have elected := groups_width Q d B (groupLabels_bound Q d B)
  have hv := Child.parent.gather Case.slots.short (labels_bound_row Q d B)
  have records := (hf.add (grouped Q d B (source_bound Q d B))).scale 100
  have install : Cost (fun i : I => 2 ^ i.m * 2 ^ i.a * 2 ^ i.n * (1 + i.T.tableWidth)) := by
    refine (groups_cost Q d B (tiles.short.mul ((short_const 1).add (tableWidth_bound Q d B)))).mono fun i => ?_
    rw [pow_add, mul_assoc]
  have gather := (hv.add records).add install
  have setup := (((hr.add (groupInput_bound Q d B)).add elected).add hf).scale 200
  have collect := ((setup.add (patchCost_bound Q d B)).add (groupCost_bound Q d B)).add gather
  exact ((hr.scale 40).add collect).add (light_bound Q d B)

theorem firstCost_bound : Cost (fun i : I => firstCost (Q.extend i.F) i.A Δ C i.r i.p) := by
  have input := Width.pack (attached Q d B) (candidate_bound Q d B)
  have head := Width.pack (attached Q d B) (headed_bound Q Δ C d B)
  exact (((input.add head).scale 1000).add (prepareCost_bound Q d B)).add (headedCost_bound Q Δ C d B)

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Cost of transporting and compressing all child labels -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Assembly Packing Case Coloring Window
variable {κ : Type} [Field κ] (Q : Gadget κ) (Δ C d B : ℕ)
local notation "I" => Case κ Q.b d B
local notation "Y" => fresh Q Δ C d B

private theorem tile_bound : Cost (fun i : I => Tile.cost i.m i.T.scheme.d i.a i.n (i.T.degree i.a Δ C)
    (i.T.WithCount i.a (b Q)) (label Q Δ C d B i)) := by
  have masks := Case.Child.parent.vector (mask_bound Q Δ C d B).long.row
  have body := Width.pack masks (grouped Q d B (walk_bound Q d B))
  have pre := Width.pack (status_bound Q d B) (Width.pack Width.bit.long.row.cost body)
  have work := ((block_const 1).add ((block_const 137).mul (word_bound Q Δ C d B).block)).add
    (label_bound Q Δ C d B).block
  refine ((pre.scale 4).add (expanded Q d B (Block.groups work))).mono fun i => ?_
  rw [Tile.cost, mul_assoc]

private theorem bank_bound : Cost (fun i : I => Tile.bankCost i.m i.T.scheme.d i.a i.n (i.T.degree i.a Δ C)
    (i.T.WithCount i.a (b Q)) (BatchDescent.Beat.walk (Q.extend i.F) i.T i.r)
    (i.p.fee (i.m + i.T.scheme.d) (BatchDescent.Beat.walk (Q.extend i.F) i.T i.r)) (precision i.T Δ C i.r)) := by
  have h := child_bound Q Δ C d B
  have hp : Long (fun i : I => precision i.T Δ C i.r) :=
    (h.address.add (mask_factor Q d B).long).add h.neighbors.long
  have in₁ := Mixed.long Case.m (((long_const 100).add (hosts.add (radius_factor Q d B).long)).pow 20)
  have in₂ := h.cost (Long.row (((long_const 100).add hp).pow 40))
  have read := Case.Child.parent.read Case.slots.short (walk_bound Q d B).block.groups
  exact (((raw_bound Q Δ C d B).scale 24).add ((in₁.add in₂).scale 4)).add (read.scale 9)

private theorem issue_bound : Cost (fun i : I =>
    let t := BatchDescent.Beat.walk (Q.extend i.F) i.T i.r
    i.T.issueCost i.a (b Q) Δ C (menu Q d B i) (e Δ B)
      (cap (Q.extend i.F) i.A i.v i.positive i.z Δ B) (meter i.L i.z Δ B) (i.A.Supplement i.a (e Δ B))
      t (i.p.fee (i.m + i.T.scheme.d) t) (precision i.T Δ C i.r)) := by
  have h := child_bound Q Δ C d B
  have h₀ := headed_bound Q Δ C d B
  have h₁ := Width.pack (graph_bound Q Δ C d B) (header_bound Q Δ C d B)
  have h₂ := raw_bound Q Δ C d B
  have h₃ := h.vector (h.stack (label_bound Q Δ C d B))
  have h₄ := Width.pack h.format (h.vector (h.stack (supplement_bound Q Δ d B)))
  have N := (bank_bound Q Δ C d B).add (tile_bound Q Δ C d B)
  have keep := (h₀.add (h₁.scale 2)).scale 4
  have run := ((h₀.add (h₂.scale 2)).scale 4).add N
  exact ((h₀.scale 20).add (keep.add run)).add (((Width.pack h₁ h₃).add (h₄.scale 2)).scale 4)

theorem secondCost_bound : Cost (fun i : I =>
    secondCost (Q.extend i.F) i.A i.L i.v i.positive i.z Δ C B i.r i.p) := by
  have h := child_bound Q Δ C d B
  have h₄ := Width.pack h.format (h.vector (h.stack (supplement_bound Q Δ d B)))
  have issue := issue_bound Q Δ C d B
  have a := attached Q d B
  have req := h.requests (place_factor Q d B).short (hop_factor Q d B).short
  exact ((a.scale 4).add issue).add (((Width.pack a h₄).add (req.scale 2)).scale 4)

theorem tailCost_bound : Case.Total (fun i : I =>
    i.A.shrinkCost (Y i) (slots i.A i.r) (copies Δ B) i.x i.y i.payload +
      208 * (Attachment.payload i.x i.y i.payload i.m).width + 4 * (i.T.Candidate i.a (b Q)).width) := by
  have h := (fresh_bound Q Δ C d B).shrinkCost (place_factor Q d B).short (copies Δ B)
  exact (h.add (Case.Child.parent.payload.scale 208)).add ((candidate_bound Q d B).total.scale 4)

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Supplying both the border labels and the return pointers to the exterior transfer -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Packing Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)
  (s : ∀ q : (frame A L (Q.b * v) z payload Δ C P).state, Poll h q)
  (hd : 0 < Δ) (hc : Δ ≤ C) (hk : 2 ^ (k Δ) ≤ K) (hs : range (T := T) Δ C r ≤ T.scheme.m)

local notation "Y" => raw Q A L v (pos h) z Δ C B r
local notation "N" => next Q A L v (pos h) z Δ C B r
local notation "k'" => slots A r
local notation "p'" => (T.scheme.d + 1)
local notation "R" => requests Q A L v (pos h) z Δ C B r
local notation "U" => out Q A L v (pos h) z Δ C B r
local notation "self" => BatchDescent.Trail.hop T.scheme.d none

abbrev wiring (Δ C : ℕ) := (requests Q A L v (pos h) z Δ C B r).pair
  (out Q A L v (pos h) z Δ C B r).format

def pending (i : Path h s) : (wiring h Δ C).obj :=
  ((swept h s hd hc i).requests, (swept h s hd hc i).result)

def supplyCost (Δ C : ℕ) := secondCost Q A L v (pos h) z Δ C B r p +
  A.sweepCost (raw Q A L v (pos h) z Δ C B r) (slots A r) (T.scheme.d + 1) +
  24 * (requests Q A L v (pos h) z Δ C B r).width + rebuildCost Q A L v (pos h) z Δ C B r p

include hk hs in
theorem supply : ∃ gate : Table F, Processor.arity gate = issueWidth Q A L v (pos h) z Δ C B r ∧
    ∀ {u : ℕ} {W : Set (Table F)}, 3 ≤ u → arity Q A L v (pos h) z Δ C B r ≤ u →
    gate ∈ W → BatchDescent.Snapshot.sweepTable Y ∈ W → A.rebuildGate N k' p' self ∈ W →
    Computes F u W (headed Q A Δ C r) (wiring h Δ C)
      (mid h s) (pending h s hd hc) (fun i => (issued h s hd hc i).sweep_weight)
      (supplyCost h Δ C) := by
  obtain ⟨gate, hw, hn⟩ := second h s hd hc hk hs
  refine ⟨gate, hw, ?_⟩
  intro u W hu fit hg ha hrec
  have start := hn hu fit hg ha
  have decode := rebuild h s hd hc hk hs hu fit hrec
  have keep := Computes.of_map (L := W) (x := fun i => (swept h s hd hc i).requests)
    (Map.circuit hu (Circuit.id F R)) (fun _ => rfl)
  have run := start.comp (keep.pair hu decode)
  simp only [mul_one] at run
  refine run.mono ?_
  unfold supplyCost
  omega

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Composing the selector test, reattachment, bit transport and compaction -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Packing Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)

local notation "a" => (T.scheme.h - r)
local notation "Y" => raw Q A L v (pos h) z Δ C B r
local notation "N" => Template.sweep Y
local notation "U" => A.transport N (slots A r)
local notation "V" => A.shrink N (slots A r) (copies Δ B)
local notation "k'" => slots A r
local notation "p'" => (T.scheme.d + 1)
local notation "D" => Attachment.payload x y payload T.scheme.m
local notation "Z" => T.Candidate a (b Q)
local notation "self" => BatchDescent.Trail.hop T.scheme.d none

variable (Δ C)
def tables (gate : Table F) :=
  insert gate (insert (BatchDescent.Snapshot.sweepTable Y)
    (insert (A.rebuildGate N k' p' self) (insert (A.shrinkGate N k' (copies Δ B))
      (insert (T.markTable a (b Q)) (T.keys a (b Q) (k Δ) P.load Δ C)))))

theorem few (gate : Table F) : (tables Δ C h gate).card ≤ 10 := by
  unfold tables
  iterate 5
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
  exact T.card_keys ..

def runCost := firstCost Q A Δ C r p + supplyCost h Δ C +
  (A.shrinkCost N k' (copies Δ B) x y payload + 208 * (D).width + 4 * (Z).width)

variable {Δ C} (s : ∀ q : (frame A L (Q.b * v) z payload Δ C P).state, Poll h q)
  (hd : 0 < Δ) (hc : Δ ≤ C)

def Carries (u : ℕ) (W : Set (Table F)) (cost : ℕ) :=
  Computes F u W ((wiring h Δ C).pair D) ((U).port x y payload)
    (fun i : CaseBit h s => (pending h s hd hc i.1, oldBits h s i)) (output h s hd hc) (fun _ => 1) cost

set_option maxHeartbeats 350000 in
theorem controller (hΔ : 3 ≤ Δ) (hg : gain Δ ≤ K) (hk : 2 ^ (k Δ) ≤ K)
    (hs : range (T := T) Δ C r ≤ T.scheme.m) :
    ∃ gate : Table F, ∀ {u cost : ℕ} {W : Set (Table F)}, 3 ≤ u → arity Q A L v (pos h) z Δ C B r ≤ u →
      A.shrinkWidth N k' (copies Δ B) ≤ u → (tables Δ C h gate : Set _) ⊆ W →
      Carries h s hd hc u W cost →
      Transforms F u W (frame A L (Q.b * v) z payload Δ C P)
        (frame V L v z payload (Δ ^ degreePower) (C ^ degreePower) (after L P K Q.ratio 1 σ))
        (runCost Δ C h + cost) := by
  obtain ⟨gate, _, net⟩ := supply h s hd hc hk hs
  refine ⟨gate, ?_⟩
  intro u cost W hu hf hsh hw ship
  simp only [tables, Finset.coe_insert, Set.insert_subset_iff] at hw
  have init := first h hk hs s hu hf hw.2.2.2.2.2 hw.2.2.2.2.1
  have act := net hu hf hw.1 hw.2.1 hw.2.2.1
  have keep := Computes.of_map (L := W) (x := oldBits h s) (Map.circuit hu (Circuit.id F D))
    (fun _ => rfl)
  have run := ((act.restrict Prod.fst).par keep).comp ship
  simp only [mul_one, Function.comp_apply] at run
  have hi : (fun i : CaseBit h s => (mid h s i.1, oldBits h s i)) =
      fun i => start (Q := Q) (r := r) i.1.1 (((s i.1.1).selector (BatchDescent.Beat.choices Q)).write i.1.2)
        i.2.1 i.2.2 := funext fun i => (start_at h s i).symm
  rw [hi] at run
  let desc := selected h s hd hc hΔ hg
  have lift := Transforms.checked hu desc (start (Q := Q) (r := r)) init run
  have result := lift.comp (Contraction.shrink hu hsh hw.2.2.2.1)
  refine result.mono ?_
  unfold runCost
  omega

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Realizing the relocation of the exposed bits of a contracted network -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Packing Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)
  (s : ∀ q : (frame A L (Q.b * v) z payload Δ C P).state, Poll h q)
  (hd : 0 < Δ) (hc : Δ ≤ C)

local notation "n" => (T.scheme.h - (T.scheme.h - r))
local notation "N" => Template.sweep (raw Q A L v (pos h) z Δ C B r)

theorem ship {W : Set (Table F)} {u : ℕ} (hu : 3 ≤ u) (hm : 1 ≤ T.scheme.m)
    (hw : A.carryWidth N (slots A r) (n + 1) payload ≤ u)
    (gate : A.carryGate N (slots A r) (n + 1) payload ∈ W) :
    Carries h s hd hc u W (A.carryCost N (slots A r) (T.scheme.d + 1) (n + 1) x y payload p) := by
  have hh : 2 ^ (n + 1) * ((payload + 1) * (2 ^ T.scheme.m + 2 ^ (T.scheme.m + (n + 1)))) < 2 ^ p.w := by
    rw [Nat.sub_sub_self h.group]
    exact fanout h
  have hm' : 1 ≤ T.scheme.m + (n + 1) := hm.trans (Nat.le_add_right ..)
  exact Attachment.carry (swept h s hd hc) (fun i => i.1.val) (moved h s hd hc)
    (fun i => i.1.property.2) (fun i => fits h i.1 (s i.1) i.2 hd hc)
    (Match.rowIndex T.scheme.m (n + 1)) (fun _ => rfl) (fun _ _ => rfl)
    (fun i => exterior h i.1 (s i.1) i.2 hd hc) hu hm hm' hh hw gate

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Realization with prescribed arity and cost budgets -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Packing Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)

local notation "n" => (T.scheme.h - (T.scheme.h - r))
local notation "N" => Template.sweep (raw Q A L v (pos h) z Δ C B r)
local notation "Y" => A.shrink N (slots A r) (copies Δ B)

theorem realize (hd : 3 ≤ Δ) (hc : Δ ≤ C) (hg : gain Δ ≤ K) (hk : 2 ^ (k Δ) ≤ K)
    (hs : range (T := T) Δ C r ≤ T.scheme.m) {u : ℕ} (hu : 3 ≤ u) (hm : 1 ≤ T.scheme.m)
    (hf : arity Q A L v (pos h) z Δ C B r ≤ u)
    (hsh : A.shrinkWidth N (slots A r) (copies Δ B) ≤ u)
    (hv : A.carryWidth N (slots A r) (n + 1) payload ≤ u) :
    ∃ W : Finset (Table F), W.card ≤ 11 ∧
      Transforms F u W (frame A L (Q.b * v) z payload Δ C P)
        (frame Y L v z payload (Δ ^ degreePower) (C ^ degreePower) (after L P K Q.ratio 1 σ))
        (runCost Δ C h + A.carryCost N (slots A r) (T.scheme.d + 1) (n + 1) x y payload p) := by
  have hp : 0 < Δ := by omega
  let s (q : (frame A L (Q.b * v) z payload Δ C P).state) := Classical.choice (elect h q hp hc hk)
  obtain ⟨gate, go⟩ := controller h s hp hc hd hg hk hs
  let keys := insert (A.carryGate N (slots A r) (n + 1) payload) (tables Δ C h gate)
  have move := ship h s hp hc (W := (keys : Set _)) hu hm hv (Finset.mem_insert_self ..)
  have run := go (W := (keys : Set _)) hu hf hsh (fun _ h => Finset.mem_insert_of_mem h) move
  exact ⟨keys, (Finset.card_insert_le ..).trans (Nat.add_le_add_right (few Δ C h gate) 1), run⟩

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Cost prior to moving the outer payload -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Packing Assembly Case
variable {κ : Type} [Field κ] (Q : Gadget κ) (Δ C d B : ℕ)

local notation "I" => Case κ Q.b d B
local notation "Y" => fresh Q Δ C d B
local notation "M" => plan Q Δ C d B

def subtotal (i : I) :=
  firstCost (Q.extend i.F) i.A Δ C i.r i.p +
  (secondCost (Q.extend i.F) i.A i.L i.v i.positive i.z Δ C B i.r i.p +
    i.A.sweepCost (M i) (slots i.A i.r) (i.T.scheme.d + 1) +
    24 * (i.A.Requests (Y i) (slots i.A i.r) (i.T.scheme.d + 1)).width +
    rebuildCost (Q.extend i.F) i.A i.L i.v i.positive i.z Δ C B i.r i.p) +
  (i.A.shrinkCost (Y i) (slots i.A i.r) (copies Δ B) i.x i.y i.payload +
    208 * (Attachment.payload i.x i.y i.payload i.m).width + 4 * (i.T.Candidate i.a (b Q)).width)

theorem subtotal_bound : Total (subtotal Q Δ C d B) := by
  have s := (fresh_bound Q Δ C d B).requests (place_factor Q d B).short (hop_factor Q d B).short
  have sub := (((secondCost_bound Q Δ C d B).add (sweepCost_bound Q Δ C d B)).add
      (s.scale 24)).add (rebuildCost_bound Q Δ C d B)
  exact (Cost.total ((firstCost_bound Q Δ C d B).add sub)).add (tailCost_bound Q Δ C d B)

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Choosing one exponent for all controllers at fixed degrees -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Packing Assembly Case

variable {κ : Type} [Field κ] (Q : Gadget κ) (Δ C d B : ℕ)
local notation "I" => Case κ Q.b d B
local notation "Y" => fresh Q Δ C d B

def shipment (i : I) :=
  i.A.carryCost (Y i) (slots i.A i.r) (i.T.scheme.d + 1) (i.n + 1) i.x i.y i.payload i.p

def shippingWidth (i : I) :=
  i.A.carryWidth (Y i) (slots i.A i.r) (i.n + 1) i.payload

structure Adequate (i : I) (H : ℕ) : Prop where
  few : 11 ≤ i.short ^ H
  degree : i.T.degree i.a Δ C ≤ H
  spans : 2 ^ e Δ B ≤ H
  counters : (meter i.L i.z Δ B).count ≤ i.base ^ H
  labels : (Y i).scheme.ℓ + (pack Q Δ C d B i).ℓ ≤ H * (i.T.scheme.ℓ + i.A.ℓ) + i.base ^ H
  arity : Beat.arity (Q.extend i.F) i.A i.L i.v i.positive i.z Δ C B i.r ≤ i.short ^ H
  shrink : i.A.shrinkWidth (Y i) (slots i.A i.r) (copies Δ B) ≤ i.short ^ H
  range : Beat.range (T := i.T) Δ C i.r ≤ i.short ^ H
  carry : shippingWidth Q Δ C d B i ≤ i.short ^ H
  size : subtotal Q Δ C d B i + shipment Q Δ C d B i ≤
    Contraction.size (x := i.x) (y := i.y) i.A i.p i.r i.z i.payload H

theorem sufficient (ha : Short (shippingWidth Q Δ C d B)) (hc : Total (shipment Q Δ C d B)) :
    ∃ H, 0 < H ∧ ∀ i : I, Adequate Q Δ C d B i H := by
  obtain ⟨j₁, h₁⟩ := (meter_bound Q Δ d B).bound
  obtain ⟨j₂, h₂⟩ := labels_bound Q Δ C d B
  obtain ⟨j₃, h₃⟩ := (arity_bound Q Δ C d B).bound
  obtain ⟨j₄, h₄⟩ := (shrinkWidth_bound Q Δ C d B).bound
  obtain ⟨j₅, h₅⟩ := (range_bound Q Δ C d B).bound
  obtain ⟨j₆, h₆⟩ := ha.bound
  obtain ⟨j₇, h₇⟩ := (subtotal_bound Q Δ C d B).add hc
  let H := 11 + maxDegree C d + 2 ^ e Δ B + j₁ + j₂ + j₃ + j₄ + j₅ + j₆ + j₇
  have hp : 0 < 2 ^ e Δ B := by positivity
  have hl : 11 ≤ H := by unfold H; omega
  refine ⟨H, by omega, fun i => ?_⟩
  have raised {n l : ℕ} (hn : 2 ≤ n) (hl : l ≤ H) : n ^ l ≤ n ^ H :=
    Nat.pow_le_pow_right (by omega) hl
  refine ⟨hl.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left i.short_two H)),
    (child_degree Q Δ C d B i).trans (by unfold H; omega), by unfold H; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h₁ i).trans (raised i.base_two (by unfold H; omega))
  · have ht : j₂ ≤ H := by unfold H; omega
    exact (h₂ i).trans (Nat.add_le_add (Nat.mul_le_mul_right _ ht) (raised i.base_two ht))
  · exact (h₃ i).trans (raised i.short_two (by unfold H; omega))
  · exact (h₄ i).trans (raised i.short_two (by unfold H; omega))
  · exact (h₅ i).trans (raised i.short_two (by unfold H; omega))
  · exact (h₆ i).trans (raised i.short_two (by unfold H; omega))
  · have ht : j₇ ≤ H := by unfold H; omega
    exact (h₇ i).trans (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (raised i.long_two ht)) (Nat.mul_le_mul_left _ (raised i.block_two ht)))
      (Nat.mul_le_mul_left _ (raised i.outer_two ht)))

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Realizing a wire-saving phase with its frozen border -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Assembly Packing
open scoped Classical

variable {κ : Type} [Field κ] (Q : Gadget κ) (Δ C d B : ℕ)

def fixed := 1 + 2 ^ (k Δ) + gain Δ

theorem fixed_pos : 0 < fixed Δ := by unfold fixed; positivity

variable {d B} (u : Case κ Q.b d B)
local notation "G" => Q.extend u.F

private theorem normalized : Input u.A u.L u.P u.p u.r Q.b (Q.b * u.v) u.v u.z u.payload d B u.K u.H u.σ := by
  rw [← u.h.units]
  exact u.h

local notation "N" => Template.sweep (raw G u.A u.L u.v (pos (Q := G) (normalized Q u)) u.z Δ C B u.r)
local notation "Y" => Attachment.shrink u.A N (slots u.A u.r) (copies Δ B)

local notation "n" => (u.T.scheme.h - (u.T.scheme.h - u.r))

-- Explicit equalities keep comparisons of widths from unfolding the
-- station tables in the template over the extension field.
private theorem plan_def : plan Q Δ C d B u = raw G u.A u.L u.v (pos (Q := G) (normalized Q u)) u.z Δ C B u.r :=
  rfl

private theorem fresh_def : fresh Q Δ C d B u = N := congrArg Template.sweep (plan_def Q Δ C u)

private theorem short_width (ha : Adequate Q Δ C d B u u.H) :
    u.A.shrinkWidth N (slots u.A u.r) (copies Δ B) ≤ (short u.A u.r u.z u.payload) ^ u.H :=
  (congrArg (fun J => u.A.shrinkWidth J (slots u.A u.r) (copies Δ B)) (fresh_def Q Δ C u)).symm.trans_le ha.shrink

private theorem combined_width (ha : Adequate Q Δ C d B u u.H) :
    (N).scheme.ℓ + (Y).ℓ ≤ u.H * (u.T.scheme.ℓ + u.A.ℓ) + u.base ^ u.H :=
  (congrArg (fun J => J.scheme.ℓ + (u.A.shrink J (slots u.A u.r) (copies Δ B)).ℓ)
    (fresh_def Q Δ C u)).symm.trans_le ha.labels

private theorem deliver_width (ha : Adequate Q Δ C d B u u.H) :
    u.A.carryWidth N (slots u.A u.r) (n + 1) u.payload ≤ (short u.A u.r u.z u.payload) ^ u.H :=
  (congrArg (fun J => u.A.carryWidth J (slots u.A u.r) (n + 1) u.payload)
    (fresh_def Q Δ C u)).symm.trans_le ha.carry

private theorem expense (ha : Adequate Q Δ C d B u u.H) :
    runCost (Q := G) Δ C (normalized Q u) + u.A.carryCost N (slots u.A u.r) (u.T.scheme.d + 1) (n + 1) u.x u.y u.payload u.p ≤
      size (x := u.x) (y := u.y) u.A u.p u.r u.z u.payload u.H := by
  let bill (J V : Template u.F) :=
    firstCost G u.A Δ C u.r u.p +
      (secondCost G u.A u.L u.v (pos (Q := G) (normalized Q u)) u.z Δ C B u.r u.p +
        u.A.sweepCost J (slots u.A u.r) (u.T.scheme.d + 1) +
        24 * (u.A.Requests V (slots u.A u.r) (u.T.scheme.d + 1)).width +
        rebuildCost G u.A u.L u.v (pos (Q := G) (normalized Q u)) u.z Δ C B u.r u.p) +
      (u.A.shrinkCost V (slots u.A u.r) (copies Δ B) u.x u.y u.payload +
        208 * (Attachment.payload u.x u.y u.payload u.m).width + 4 * (u.T.Candidate u.a (b Q)).width) +
      u.A.carryCost V (slots u.A u.r) (u.T.scheme.d + 1) (n + 1) u.x u.y u.payload u.p
  exact (congrArg₂ bill (plan_def Q Δ C u) (fresh_def Q Δ C u)).symm.trans_le ha.size

private theorem hardware (hd : 3 ≤ Δ) (hc : Δ ≤ C) (hk : fixed Δ ≤ u.K)
    (ha : Adequate Q Δ C d B u u.H) :
    ∃ W : Finset (Table u.F), W.card ≤ (short u.A u.r u.z u.payload) ^ u.H ∧
      Transforms u.F ((short u.A u.r u.z u.payload) ^ u.H) W (frame u.A u.L (Q.b * u.v) u.z u.payload Δ C u.P)
        (frame Y u.L u.v u.z u.payload (Δ ^ degreePower) (C ^ degreePower) (after u.L u.P u.K Q.ratio 1 u.σ))
        (size (x := u.x) (y := u.y) u.A u.p u.r u.z u.payload u.H) := by
  have h := normalized Q u
  have h₁ : 2 ^ (k Δ) ≤ u.K := ((Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans hk
  have h₂ : gain Δ ≤ u.K := (Nat.le_add_left ..).trans hk
  have wid : range (T := u.T) Δ C u.r ≤ u.T.scheme.m := ha.range.trans h.small
  have low : 3 ≤ (short u.A u.r u.z u.payload) ^ u.H := (by decide : 3 ≤ 11).trans ha.few
  have hm : 1 ≤ u.T.scheme.m := ((by decide : 1 ≤ 11).trans ha.few).trans h.small
  obtain ⟨keys, hkeys, run⟩ := realize (Q := G) (normalized Q u) hd hc h₂ h₁ wid low hm ha.arity
    (short_width Q Δ C u ha) (deliver_width Q Δ C u ha)
  have last := run.mono (expense Q Δ C u ha)
  have hr : (G).ratio = Q.ratio := rfl
  rw [hr] at last
  exact ⟨keys, hkeys.trans ha.few, last⟩

theorem build (hd : 3 ≤ Δ) (hc : Δ ≤ C) (hk : fixed Δ ≤ u.K)
    (ha : Adequate Q Δ C d B u u.H) :
    Nonempty (Output u.A u.L u.P u.p u.r (Q.b * u.v) u.v u.z u.payload Δ (Δ ^ degreePower)
      C (C ^ degreePower) u.K u.H Q.ratio 1 u.σ) := by
  have h := normalized Q u
  have hp : 0 < u.K := (fixed_pos Δ).trans_le hk
  obtain ⟨keys, hkeys, run⟩ := hardware Q Δ C u hd hc hk ha
  refine ⟨⟨N, Y, Nat.sub_add_cancel h.group, Nat.le_add_right .., ?_, ha.degree, h.full, rfl,
    ha.spans, ?_, ?_, ha.counters, combined_width Q Δ C u ha, keys, hkeys, run⟩⟩
  · change u.T.scheme.m + (n + 1) ≤ _
    rw [Nat.sub_sub_self h.group]; omega
  · change n + u.A.k ≤ _
    rw [Nat.sub_sub_self h.group]; omega
  · change 2 ^ max u.A.e (e Δ B) ≤ 2 ^ u.A.e + u.H
    rcases le_total u.A.e (e Δ B) with hl|hl
    · rw [max_eq_right hl]
      exact ha.spans.trans (Nat.le_add_left ..)
    · rw [max_eq_left hl]
      exact Nat.le_add_right ..

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Uniform realization of a contraction step over all finite extensions -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction
open Beat

theorem subroundRule (κ : Type) [Field κ] : SubroundRule κ := by
  intro Q Δ hd
  refine ⟨fixed Δ, fixed_pos Δ, fun C d B hc => ?_⟩
  obtain ⟨H, hH, fit⟩ := sufficient Q Δ C d B (carryWidth_bound Q Δ C d B) (carrySize_bound Q Δ C d B)
  refine ⟨H, hH, ?_⟩
  intro F _ _ _ x y T A L P p r u v z payload σ h
  have eq := h.units
  subst u
  let i : Case κ Q.b d B := ⟨F, x, y, T, A, L, P, p, r, Q.b * v, v, z, payload, fixed Δ, H, σ, h⟩
  exact build Q Δ C i hd hc le_rfl (fit i)

end Unification.OmegaNetworks.Compression.Rounds.Contraction
end

/-!
# One working subfield and a common range of round widths

The concentration and the beat use different packet sizes. Choose
both from the width alone, before specifying the working extension
or any of the terms in the local expansion.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction
open Filter SphereScale

structure Window (k : Type) [Field k] (s : Plan) where
  F : Type
  [field : Field F]
  [finite : Fintype F]
  [ext : Algebra k F]
  p : ℕ
  l : ℕ
  b : ℕ
  T₀ : ℕ
  [prime : Fact p.Prime]
  [char : CharP F p]
  large : localDegree < s.D
  coefficient : s.C = Rounds.Input.terminalExponent localDegree 10
  scales : ∀ T ≥ T₀, ∃ d z, Scales localDegree 10 s.D T (p ^ l) b d ∧
    SphereScale.Ready F 10 s.D localDegree (p ^ l) b d ∧
    0 < z ∧ (s.b * z) * s.D ^ s.c ≤ T ∧ T ≤ z * s.M

attribute [instance] Window.field Window.finite Window.ext Window.prime Window.char

variable {k : Type} [Field k] {s : Plan}

theorem makeWindow [Finite k] (sync : Unification.OmegaNetworks.Compression.Prices.SharedPrice (AlgebraicClosure k))
    (hs : s.Fits) (hb : 0 < s.b) (hc : s.C = Rounds.Input.terminalExponent localDegree 10)
    (hd : localDegree + 2 * SphereScale.budget localDegree ≤ s.d) : Nonempty (Window k s) := by
  have large : s.d < s.D := Nat.lt_two_pow_self
  have hd' : 2 * SphereScale.budget localDegree ≤ s.D := by omega
  obtain ⟨F, _, _, _, p, l, b, _, _, sc⟩ := SphereScale.choose (ℓ := 10) k sync hd'
  obtain ⟨T₀, ht⟩ := eventually_atTop.mp sc
  refine ⟨⟨F, p, l, b, T₀ + s.b * s.D ^ s.c, by omega, hc, ?_⟩⟩
  intro T hT
  obtain ⟨d, hs', hr⟩ := ht T (by omega)
  obtain ⟨z, hz, hl, hu⟩ := s.units hs hb T (by omega)
  exact ⟨d, z, hs', hr, hz, hl, hu⟩

theorem Window.extension (w : Window k s) (K : Type) [Field K] [Fintype K] [Algebra w.F K]
    {A T h : ℕ} (ht : T ≤ h ^ 4) (hk : A * (1 + h ^ 4) ^ A ≤ Fintype.card K) :
    ExpChar K w.p ∧ A * (1 + T) ^ A ≤ Fintype.card K := by
  have : CharP K w.p := charP_of_injective_algebraMap' w.F w.p
  refine ⟨inferInstance, le_trans ?_ hk⟩
  gcongr

end Unification.OmegaNetworks.Compression.Rounds.Contraction
end

/-! # Cost of a reset election over the working field -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Assembly Case Coloring Template

variable {F : Type} [Field F] (Δ t d B : ℕ)
local notation "I" => Case F 1 d B
local notation "K" => keyBits d B
local notation "D" => digits Δ d B

private theorem projectSize {A Z : I → Format}
    (h : Cost (fun i => (A i).width)) (j : Cost (fun i => (Z i).width)) :
    Cost (fun i => Mix.project (A i) (Z i)) :=
  (h.add (j.scale 2)).scale 4

private theorem sourceSize : Cost (fun i : I => (Mix.Sources i.T).width) := by
  refine (data_short d B).block.blocks.hosts.mono fun i => ?_
  rw [Format.width_vec, Format.width_vec]

private theorem callWidth : Short (fun i : I => 1 + Mix.arity i.T (K i) (D i)) :=
  (short_const 1).add (summaryWidth Δ d B)

private theorem tallySize : Cost (fun i : I => Mix.tallyCost i.T (K i) (D i)) := by
  have hd := (summandWidth (F := F) Δ d B).block.blocks
  have h₁ : Row (fun i : I => (Mix.Digits i.T (D i)).width) :=
    hd.mono fun _ => (Format.width_vec ..).le
  have h₂ : Row (fun i : I => (Mix.Split i.T (D i)).width) := by
    refine hd.mono fun i => ?_
    simp only [Mix.Split, Summand, Mixing.Matrix, Mixing.Num, Format.width_pair, Format.width_vec,
      Format.width_addr, mul_add, le_refl]
  have hp := (h₁.add (h₂.scale 2)).scale 4
  have c := counterBits (F := F) d B
  have hs := (Short.block (((short_const 3).mul c).add (((short_const 100).add c).pow 5))).blocks
  have ht : Row (fun i : I => Mixing.collectCost i.height i.T.scheme.d i.T.CounterBits) := by
    refine (hs.left Case.slots.short.block).mono fun i => ?_
    rw [Mixing.collectCost, mul_assoc]
  have hw := callWidth (F := F) Δ d B
  have hb := (Short.block (((short_const 100).add (indices_bound (F := F) Δ d B)).pow 5)).blocks
  have hl : Row (fun i : I => Mix.localCost i.T (K i) (D i)) :=
    (hw.block.blocks.add hp).add (((hb.scale 4).add hw.long.row).add (ht.scale 4))
  exact (projectSize d B Case.Child.parent.format (sourceSize d B)).add hl.hosts

private theorem depthSize : Cost (fun i : I => (i.T.Depths (K i)).width) := by
  refine (Mixed.long Case.m (Short.long (keys_bound d B).of_exp)).mono fun i => ?_
  rw [Format.width_vec, Format.width_addr]

private theorem netSize : Cost (fun i : I => (i.T.NetworkDepths (K i)).width) :=
  pair_budget d B Case.Child.parent.format (depthSize d B)

private theorem travelSize : Cost (fun i : I => (Mix.Travel i.T (K i)).width) :=
  pair_budget d B (netSize d B) (depthSize d B)

private theorem nearSize : Cost (fun i : I => i.T.nearCost (K i)) := by
  have hq : Cost (fun i : I => (Format.vec i.T.scheme.d (Perm i.m)).width) := by
    refine ((Mixed.long Case.m hosts).left Case.slots.short.block).mono fun i => ?_
    rw [Format.width_vec, Format.width_vec, Format.width_addr]
  have h := projectSize d B (netSize d B) (pair_budget d B (depthSize d B) hq)
  have v := (hosts.add (keys_bound (F := F) d B).long.of_exp).add Case.slots.short.long
  exact h.add ((Mixed.long Case.m (((long_const 100).add v).pow 12)).scale 4)

private theorem gatherSize : Cost (fun i : I => Mix.gatherCost i.T (K i)) := by
  have hn : Cost (fun i : I => (i.T.Next (K i)).width) := by
    refine (Mixed.long Case.m (Case.slots.short.long.mul (keys_bound d B).long.of_exp)).mono fun i => ?_
    rw [Format.width_vec, Format.width_vec, Format.width_addr]
  have h := travelSize (F := F) d B
  exact (((h.scale 24).add (projectSize d B h (netSize d B))).add (nearSize d B)).add
    (projectSize d B (pair_budget d B h hn) (Case.Child.parent.vector (windowWidth d B).long.row))

private theorem waveSize : Cost (fun i : I => Mix.waveCost i.T (K i) (D i) (i.height - t - i.a)) := by
  have hn : Short (fun i : I => i.height - t - i.a) :=
    (height_short d B).mono (fun i => (Nat.sub_le ..).trans (Nat.sub_le ..))
  have h := (((netSize (F := F) d B).scale 24).add (gatherSize d B)).add (callWidth Δ d B).long.row.hosts
  exact (projectSize d B (netSize d B) (depthSize d B)).add (h.left hn.block)

private theorem profileSize : Cost (fun i : I => Mix.profileCost i.T (K i) (D i)) := by
  have a := (headWidth (F := F) d B).long.row
  have b : Row (fun i : I => (Mixing.Num i.height i.T.profileBits).width) := by
    refine ((Short.block (Case.bits.add counters)).blocks).mono fun i => ?_
    rw [Format.width_vec, Format.width_addr]
  have sides := pair_budget d B (Case.Child.parent.vector a) (Case.Child.parent.vector b)
  have rows : Cost (fun i : I => (i.T.profileShape (K i)).width) :=
    Case.Child.parent.vector ((a.add b).mono (fun _ => (Format.width_pair ..).le))
  have w := callWidth (F := F) Δ d B
  have n := netSize (F := F) d B
  have h₁ := ((projectSize d B n (travelSize d B)).add (gatherSize d B)).add w.long.row.hosts
  have h₂ := (projectSize d B n (sourceSize d B)).add w.block.blocks.hosts
  exact (((n.scale 20).add h₁).add h₂).add (projectSize d B sides rows)

theorem summaryCost : Cost (fun i : I =>
    Mix.cost i.T (K i) (indices i.T Δ i.z B) (i.height - t - i.a)) := by
  have hs := Case.Child.parent.vector (stats_bound (F := F) d B).long.row
  have hf := pair_budget d B Case.Child.parent.format hs
  have hb := pair_budget d B hf (depthSize d B)
  have h := ((Case.Child.parent.format.scale 48).add (tallySize (F := F) Δ d B)).add (hf.scale 24)
  have h' := ((h.add (projectSize d B hf (netSize d B))).add (waveSize Δ t d B)).add (hb.scale 20)
  have h'' := (h'.add (projectSize d B hb (netSize d B))).add (profileSize Δ d B)
  refine ((h''.add (profile_cost Δ d B)).add (projectSize d B hb hs)).mono fun i => ?_
  unfold Mix.cost
  rw [add_assoc _ (Mixing.extractionCost ..)]

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Bounds for the complete dictionary writer -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Packing Assembly Assembly.History.Reset Case Coloring

variable {F : Type}

private theorem graph_le (D : Template F) : (Tile.graph D).width ≤ D.format.width := by
  rw [Template.width]
  simp only [Tile.graph, Neighborhood.Rows, Group.Flags, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit, ← mul_add]
  apply Nat.mul_le_mul_left
  ring_nf
  omega

variable [Field F] {Y l : ℕ} (P : Rotor F Y l) (Δ C t d B : ℕ)
local notation "I" => Case F 1 d B
local notation "keys" => keyBits d B
local notation "walk" => depth d B
local notation "dest" => child P Δ C t d B
local notation "growBy" => Reset.shift P Δ d B

theorem graph_bound : Cost (fun i : I => (Tile.graph (dest i)).width) :=
  (child_bound P Δ C t d B).format.mono (fun i => graph_le (dest i))

theorem whole_bound : Cost (fun i : I => (Tile.whole i.T (dest i)).width) := by
  have H := child_bound P Δ C t d B
  have aux : Cost (fun i : I => (BatchDescent.Trail.controls i.T.scheme (dest i).scheme 0).width) := by
    have len := ((short_const 1).add (height_short (F := F) d B)).add Case.spans.short.of_exp
    refine (H.cost (H.layer (Short.block (H.spans.mul len)))).mono fun i => ?_
    rw [BatchDescent.Trail.width_controls, H.single, i.h.single, add_zero, add_zero, add_zero,
      pow_add 2 (dest i).scheme.h, mul_assoc, mul_assoc]
  exact pair_budget d B H.format aux

theorem printCost_bound {H : I → ℕ} (hs : Cost H) : Cost (fun i : I =>
    Tile.printCost i.T (dest i) (keys i) (walk i) (growBy i) (readCost P Δ C t d B i) (H i)) := by
  have hd := child_bound P Δ C t d B
  have hbody := carry_blocks P Δ C t d B (answer_bound P Δ C t d B)
  have hj := (pair_budget d B (graph_bound P Δ C t d B) hbody).add ((whole_bound P Δ C t d B).scale 2)
  have hg := hd.cost (hd.layer ((block_const 1).add (printWidth_bound P Δ C t d B).block))
  have hw := (((pair_bound d B).scale 20).add hs).add (windowCost_bound P Δ C t d B)
  exact (hw.add hg).add (hj.scale 4)

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Charging relative headers to short records -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Packing Assembly Assembly.History.Reset Case Coloring

variable {F : Type} [Field F] {Y l : ℕ} (P : Rotor F Y l) (Δ C t d B : ℕ)
local notation "I" => Case F 1 d B
local notation "keys" => keyBits d B
local notation "walk" => depth d B
local notation "dest" => child P Δ C t d B
local notation "growBy" => Reset.shift P Δ d B

theorem vertex_bound : Short (fun i : I => (Tile.vertexFormat i.T (dest i) (keys i) (walk i) (growBy i)).width) := by
  refine ((short_const 1).add (sample_bound P Δ d B)).mono fun i => ?_
  rw [Format.width_pair, Format.width_bit]

theorem suffix_bound : Short (fun i : I => (History.Reset.Child.Suffix i.T.scheme.d (growBy i) (dest i).scheme.d).width) := by
  have H := child_bound P Δ C t d B
  have addr := ((Case.slots.short.of_exp.add (short_const 1)).add H.growth.of_exp)
  refine ((short_const 2).add (H.neighbors.mul ((short_const 2).add addr))).mono fun i => ?_
  simp only [History.Reset.Child.Suffix, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]
  rw [Format.width_addr]

theorem headerWidth_bound : Short (fun i : I => Tile.headerWidth i.T (dest i) (keys i) (walk i) (growBy i)) :=
  (vertex_bound P Δ C t d B).add (suffix_bound P Δ C t d B)

theorem request_bound : Cost (fun i : I => (Tile.request i.T (dest i) (keys i) (walk i) (growBy i)).width) := by
  have nav : Cost (fun i : I => (Neighborhood.Rows i.m i.T.scheme.d).width) := by
    refine (Mixed.long Case.m (Case.slots.short.long.mul hosts)).mono fun i => ?_
    rw [Format.width_vec, Format.width_vec, Format.width_addr]
  have keys' : Cost (fun i : I =>
      (Format.vec (i.m + growBy i) (Tile.vertexFormat i.T (dest i) (keys i) (walk i) (growBy i))).width) := by
    refine ((vertex_bound P Δ C t d B).long.row.expand (child_factor P Δ d B).short.block).mono fun i => ?_
    rw [Format.width_vec]
  exact pair_budget d B nav keys'

theorem keyCost_bound : Cost (fun i : I =>
    Tile.headerCost i.T (dest i) (keys i) (walk i) (growBy i) (readCost P Δ C t d B i)) := by
  have query := carry_blocks P Δ C t d B (sample_bound P Δ d B)
  have init := (((pair_bound d B).add query).add (request_bound P Δ C t d B)).scale 100
  have gate := ((short_const 1).add (headerWidth_bound P Δ C t d B))
  exact (init.add (windowCost_bound P Δ C t d B)).add
    ((Short.long gate).row.expand (child_factor P Δ d B).short.block)

theorem headerCost_bound : Cost (fun i : I =>
    Tile.headerCost i.T (dest i) (keys i) (walk i) (growBy i) (readCost P Δ C t d B i) +
      4 * History.Reset.Child.buildCost i.m i.T.scheme.d (growBy i) (dest i).scheme.d) := by
  have old : Long (fun i : I => 2 ^ i.T.scheme.d) := Case.slots.short.long
  have H := child_bound P Δ C t d B
  have grow : Long (fun i : I => 2 ^ growBy i) := H.growth.long
  have new : Long (fun i : I => 2 ^ (dest i).scheme.d) := H.neighbors.long
  have head := ((long_const 1000).mul grow).mul new
  have tail' := ((long_const 4).add grow.of_exp).add hosts
  have h := Mixed.long Case.m (((head.mul old).mul ((long_const 2).add old.of_exp)).mul tail')
  refine ((keyCost_bound P Δ C t d B).add (h.scale 4)).mono fun i => ?_
  unfold History.Reset.Child.buildCost
  rw [pow_add, pow_add, pow_add]
  exact le_of_eq (by ring)

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Uniform bounds for issuing the frozen-station requests -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Packing Assembly Assembly.History.Reset Case Coloring

variable {F : Type} [Field F] {Y l : ℕ} (P : Rotor F Y l) (Δ C t d B : ℕ)
local notation "I" => Case F 1 d B
local notation "keys" => keyBits d B
local notation "walk" => depth d B
local notation "dest" => child P Δ C t d B
local notation "growBy" => Reset.shift P Δ d B

theorem queryWidth_bound : Short (fun i : I =>
    Tile.queryWidth i.T (dest i) i.A (keys i) (walk i) (growBy i) (i.n + i.A.k)) := by
  have hj : Short (fun i : I => 2 ^ (i.n + i.A.k)) := tiles.short.exp_add stations.short
  have hp : Short (fun _ : I => 2 ^ 0) := short_const 1
  have h := (child_bound P Δ C t d B).orders hj hp
  exact (sample_bound P Δ d B).add (Width.pair Width.bit h)

theorem attachedWidth_bound : Short (fun i : I =>
    Tile.attachedWidth i.T (dest i) i.A (keys i) (walk i) (growBy i) (i.n + i.A.k)) := by
  have h := (printWidth_bound P Δ C t d B).add (headerWidth_bound P Δ C t d B)
  refine (h.add (queryWidth_bound P Δ C t d B)).mono fun i => ?_
  unfold Tile.attachedWidth
  omega

theorem attachedCost_bound : Cost (fun i : I =>
    Tile.attachedCost i.T (dest i) i.A (keys i) (walk i) (growBy i) (i.n + i.A.k)
      (readCost P Δ C t d B i)) := by
  have hd := child_bound P Δ C t d B
  have hs : Cost (fun i : I => i.A.format.width) := Case.Child.parent.attached Case.labels
  have hwrite := printCost_bound P Δ C t d B (headerCost_bound P Δ C t d B)
  have proj := ((whole_bound P Δ C t d B).add (hd.format.scale 2)).scale 4
  have hw := ((hs.scale 4).add ((pair_bound d B).scale 20)).add (hwrite.add proj)
  have localGate := hd.cost (hd.layer ((block_const 1).add (queryWidth_bound P Δ C t d B).block))
  exact (hw.add (windowCost_bound P Δ C t d B)).add localGate

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Uniform costs of the reset controller over working fields -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Assembly Packing Case

variable {F : Type} [Field F] {Y w : ℕ} (R : Rotor F Y w) (Δ C t d B : ℕ)
local notation "I" => Case F 1 d B
local notation "dst" => swept R Δ C t d B

theorem zero_width : Short (fun _ : I => 2 ^ 0) := short_const 1

def arity (i : I) := width (R.extend i.F) i.A i.L i.u t i.z Δ C B i.r
def control (i : I) := controlCost (R.extend i.F) i.A i.L i.u t i.z Δ C B i.r i.p
def rebuild (i : I) := rebuildCost (R.extend i.F) i.A i.L i.u t i.z Δ C B i.r i.p

theorem width_bound : Short (arity R Δ C t d B) := by
  have h := swept_bound R Δ C t d B
  have a := (summaryWidth (F := F) Δ d B).add (attachedWidth_bound R Δ C t d B)
  have b := ((short_const 2).mul h.bits)
  have c := h.rebuildWidth (seats_bound d B).short (p := fun _ => 0) (zero_width d B)
  exact (a.add b).add c

theorem control_bound : Cost (control R Δ C t d B) := by
  have h := child_bound R Δ C t d B
  have s : Cost (fun i : I => i.A.format.width) := Case.Child.parent.attached Case.labels
  have setup := (s.scale 40).add (summaryCost Δ t d B)
  have sweep := h.sweepCost (seats_bound d B).short (p := fun _ => 0) (zero_width d B)
  exact (setup.add (attachedCost_bound R Δ C t d B)).add sweep

theorem rebuild_bound : Cost (rebuild R Δ C t d B) := by
  have h := swept_bound R Δ C t d B
  exact h.rebuildCost (seats_bound d B).short (p := fun _ => 0) (zero_width d B)

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-!
# A reset phase over every finite extension

The bound on physical expansion is chosen before fixing the full
graph degree. Exponents for the control costs can then depend on
that degree. Only the alphabet size uses the working field.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Assembly Packing Case

variable {F : Type} [Field F] {Y w : ℕ} (R : Rotor F Y w) (Δ t : ℕ)
    (κ : ℝ)

def factor := 1 + 2 ^ t + gain t + Nat.clog 2 (resetPositions R Δ)

variable (C d B : ℕ)
local notation "I" => Case F 1 d B
local notation "ρ" => (2 * resetWidth κ w)

def Implements (i : I) (n k : ℕ) : Prop :=
  ∃ keys : Finset (Table i.F), keys.card ≤ k ∧
    Transforms i.F (i.short ^ i.H) keys (frame i.A i.L i.u i.z i.payload Δ C i.P)
      (frame (target R Δ C t d B i) i.L i.u i.z i.payload 3 (C ^ (900 + Y + 1)) (after i.L i.P i.K ρ ρ i.σ)) n

def demands (i : I) :=
  3 + arity R Δ C t d B i + i.T.scheme.d + shift R Δ d B i +
    (swept R Δ C t d B i).scheme.d +
    i.A.shrinkWidth (swept R Δ C t d B i) (seats d B i) (copies t B)

theorem demands_bound : Short (demands R Δ t C d B) := by
  have h := swept_bound R Δ C t d B
  have s := h.shrinkWidth (seats_bound d B).short (copies t B)
  exact (((((short_const 3).add (width_bound R Δ C t d B)).add Case.slots.short.of_exp).add
    h.growth.of_exp).add h.neighbors.of_exp).add s

theorem output_of_control {size keys need : I → ℕ} (hcost : Total size) (hkeys : Short keys) (hneed : Short need)
    (run : ∀ i : I, i.u = i.v → factor R Δ t ≤ i.K →
      demands R Δ t C d B i ≤ i.short ^ i.H → need i ≤ i.short ^ i.H →
      Implements R Δ t κ C d B i (size i) (keys i)) :
    ∃ H, 0 < H ∧ ∀ (E : Type) [Field E] [Fintype E] [Algebra F E]
      {x y : Wire} {T : Template E} (A : Attachment T) (L : BorderLimit E x y)
      (P : Bound) (p : Prices E) (r u v z payload : ℕ) (σ : ℝ),
      Input A L P p r 1 u v z payload d B (factor R Δ t) H σ →
      Nonempty (Output A L P p r u v z payload Δ 3 C (C ^ (900 + Y + 1)) (factor R Δ t) H ρ ρ σ) := by
  obtain ⟨a, ha⟩ := hcost
  obtain ⟨b, hb⟩ := hkeys.bound
  obtain ⟨c, hc⟩ := (meter_bound (F := F) t d B).bound
  obtain ⟨q, hq⟩ := labels_bound R Δ C t d B
  obtain ⟨g, hg⟩ := ((demands_bound R Δ t C d B).add hneed).bound
  let H := 1 + degree C Y + 2 ^ (e t B) + a + b + c + q + g
  have pos := Nat.two_pow_pos (e t B)
  refine ⟨H, by unfold H; omega, ?_⟩
  intro E _ _ _ x y T A L P p r u v z payload σ h
  have hv : u = v := h.units.trans (one_mul _)
  subst v
  let i : I := ⟨E, x, y, T, A, L, P, p, r, u, u, z, payload, _, H, σ, h⟩
  have step {m n : ℕ} (hm : 2 ≤ m) (hn : n ≤ H) : m ^ n ≤ m ^ H :=
    Nat.pow_le_pow_right (by omega) hn
  have hp := (hg i).trans (step i.short_two (by unfold H; omega))
  obtain ⟨labels, hl, hnet⟩ := run i rfl le_rfl ((Nat.le_add_right ..).trans hp) ((Nat.le_add_left ..).trans hp)
  have lim : q ≤ H := by unfold H; omega
  have count : 2 ^ e t B ≤ H := by unfold H; omega
  let N := swept R Δ C t d B i
  refine ⟨⟨N, target R Δ C t d B i, Nat.sub_add_cancel h.group, Nat.le_add_right .., ?_, ?_, h.full,
    rfl, count, ?_, ?_, (hc i).trans (step i.base_two (by unfold H; omega)), ?_, labels,
    (hl.trans (hb i)).trans (step i.short_two (by unfold H; omega)), hnet.mono ?_⟩⟩
  · change T.scheme.m + (T.scheme.h - (T.scheme.h - r) + Nat.clog 2 (resetPositions R Δ)) ≤ _
    rw [Nat.sub_sub_self h.group]
    unfold factor
    have := Nat.two_pow_pos t
    omega
  · exact (child_degree R Δ C t d B i).le.trans (by unfold H; omega)
  · change T.scheme.h - (T.scheme.h - r) + A.k ≤ _
    rw [Nat.sub_sub_self h.group]
    omega
  · change 2 ^ max A.e (e t B) ≤ 2 ^ A.e + H
    rcases max_choice A.e (e t B) with he|he <;> rw [he]
    · exact Nat.le_add_right ..
    · exact count.trans (Nat.le_add_left ..)
  · exact (hq i).trans (Nat.add_le_add (Nat.mul_le_mul_right _ lim) (step i.base_two lim))
  · refine (ha i).trans ?_
    change 2 ^ i.m * i.long ^ a + 2 ^ (i.m + i.height) * i.block ^ a + (wd x + wd y) * i.outer ^ a ≤
      2 ^ i.m * i.long ^ H + 2 ^ (i.m + i.height) * i.block ^ H + (wd x + wd y) * i.outer ^ H
    have hi : a ≤ H := by unfold H; omega
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (step i.long_two hi))
      (Nat.mul_le_mul_left _ (step i.block_two hi))) (Nat.mul_le_mul_left _ (step i.outer_two hi))

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Room for transferring exterior bits between a host and its children -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Assembly Packing Case

variable {F : Type} [Field F] {Y w : ℕ} (R : Rotor F Y w) (Δ C t d B : ℕ)
local notation "I" => Case F 1 d B
local notation "dst" => swept R Δ C t d B
local notation "xtra" => shift R Δ d B
local notation "s" => seats d B

def requirement (i : I) := i.A.carryWidth (dst i) (s i) (xtra i) i.payload +
  2 + 2 * (xtra i) + i.payload

theorem requirement_bound (h : Short (fun i : I => i.A.carryWidth (dst i) (s i) (xtra i) i.payload)) :
    Short (requirement R Δ C t d B) := by
  have hb : Base (fun i : I => i.payload) := by
    refine Poly.of_le base_two fun i => ?_
    unfold Case.base Contraction.base
    exact (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  exact ((h.add (short_const 2)).add ((short_const 2).mul (child_factor R Δ d B).short.of_exp)).add hb.short

private theorem large {m v j q : ℕ} (h : 2 + 2 * j + q ≤ m) (hv : 2 * m ≤ v) :
    2 ^ j * ((q + 1) * (2 ^ m + 2 ^ (m + j))) < 2 ^ v := by
  calc
    _ ≤ 2 ^ j * (2 ^ q * (2 ^ (m + j) + 2 ^ (m + j))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.lt_two_pow_self (n := q))
        (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) _))
    _ = 2 ^ (j + q + (m + j) + 1) := by rw [pow_succ, pow_add, pow_add, pow_add, pow_add]; ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem volume (i : I) (h : requirement R Δ C t d B i ≤ i.short ^ i.H) :
    2 ^ (xtra i) * ((i.payload + 1) * (2 ^ i.m + 2 ^ (dst i).scheme.m)) < 2 ^ i.p.w := by
  have hs : requirement R Δ C t d B i ≤ i.m := h.trans i.h.small
  unfold requirement at hs
  exact large (m := i.m) (j := xtra i) (by omega) i.h.upper

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Installing one elected reset over the working field -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Assembly Packing
open scoped Classical
section
variable {F : Type} [Field F] [Fintype F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ κ : ℝ}

namespace Choice
variable [NeZero Y] [NeZero w] {h : Input A L P p r 1 u u z payload d B K H σ}
    {s : Slice Δ Y w t} {hC : Δ ≤ C} {hk : 2 ^ t ≤ K} {R : Rotor F Y w} {hc : 1 ≤ κ}
    {cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w}
    (E : Choice h s hC hk R hc cost)

local notation "src" => (frame A L u z payload Δ C P)
local notation "N" => Template.sweep (raw R T L u t z Δ C B r)
local notation "k'" => slots A r
local notation "sfx" => History.Reset.Child.extra R Δ (T.scheme.h - (T.scheme.h - r))

private theorem ship {v : ℕ} {W : Set (Table F)} (hu : 3 ≤ v) (hm : 1 ≤ T.scheme.m)
    (ht : 2 ^ sfx * ((payload + 1) * (2 ^ T.scheme.m + 2 ^ (N).scheme.m)) < 2 ^ p.w)
    (hw : A.carryWidth N k' sfx payload ≤ v) (gate : A.carryGate N k' sfx payload ∈ W) :
    E.Carries v W (A.carryCost N k' 0 sfx x y payload p) := by
  have hm' : 1 ≤ (N).scheme.m := hm.trans (Nat.le_add_right _ sfx)
  unfold Carries next
  exact Attachment.carry E.swept (fun q => q.val) E.result (fun q => q.property.2) E.fits
    (Match.rowIndex T.scheme.m sfx) (fun _ => rfl) (fun _ _ => rfl) E.exterior
    hu hm hm' ht hw gate

end Choice

end

variable {F : Type} [Field F] {Y w : ℕ} (R : Rotor F Y w) (Δ C t d B : ℕ)
local notation "I" => Case F 1 d B
local notation "N" => swept R Δ C t d B
local notation "j" => shift R Δ d B
local notation "k" => seats d B

def work (i : I) :=
  runCost (R.extend i.F) i.A i.L i.u t i.z Δ C B i.r i.payload i.p +
    i.A.carryCost (N i) (k i) 0 (j i) i.x i.y i.payload i.p

set_option maxHeartbeats 500000 in
theorem transfer [NeZero Y] [NeZero w] (s : Slice Δ Y w t)
    (hC : Δ ≤ C) {κ : ℝ} (hc : 1 ≤ κ) (cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w)
    (i : I) (hv : i.u = i.v) (hK : factor R Δ t ≤ i.K)
    (hd : demands R Δ t C d B i ≤ i.short ^ i.H) (hr : requirement R Δ C t d B i ≤ i.short ^ i.H) :
    Implements R Δ t κ C d B i (work R Δ C t d B i) 19 := by
  have hu : Input i.A i.L i.P i.p i.r 1 i.u i.u i.z i.payload d B i.K i.H i.σ := by
    have h := i.h
    rwa [← hv] at h
  have ht : 2 ^ t ≤ i.K := by unfold factor at hK; omega
  have hg : gain t ≤ i.K := by unfold factor at hK; have := Nat.two_pow_pos t; omega
  obtain ⟨E⟩ : Nonempty (Choice hu s hC ht (R.extend i.F) hc cost) := ⟨choose hu s hC ht (R.extend i.F) hc cost⟩
  have hm : (N i).scheme.m = i.m + j i := rfl
  have hs : i.short ^ i.H ≤ i.m := i.h.small
  have hw : 2 * i.m ≤ i.p.w := i.h.upper
  unfold demands at hd
  have h₃ : 3 ≤ i.short ^ i.H := by omega
  have h₁ : 1 ≤ i.m := by omega
  have hwidth : arity R Δ C t d B i ≤ i.short ^ i.H := by omega
  have hunder : i.m + i.T.scheme.d ≤ i.p.w := by omega
  have hlarge : (N i).scheme.m + (N i).scheme.d ≤ i.p.w := by omega
  have hfit : i.A.shrinkWidth (N i) (k i) (copies t B) ≤ i.short ^ i.H := by omega
  obtain ⟨labels, hcard, net⟩ := E.controller h₃ hwidth h₁ hunder hlarge hg hfit
  let gate := i.A.carryGate (N i) (k i) (j i) i.payload
  let W := insert gate labels
  have ha : i.A.carryWidth (N i) (k i) (j i) i.payload ≤ i.short ^ i.H := by
    unfold requirement at hr
    omega
  have carry : E.Carries (i.short ^ i.H) W (i.A.carryCost (N i) (k i) 0 (j i) i.x i.y i.payload i.p) := by
    exact E.ship h₃ h₁ (volume R Δ C t d B i hr) ha (Finset.mem_insert_self ..)
  unfold Implements target work seats swept child
  refine ⟨W, (Finset.card_insert_le ..).trans (by omega), ?_⟩
  exact net (Finset.subset_insert ..) carry

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Uniform attached reset at fixed core degree -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction
open Assembly Packing

namespace Reset
open Case

variable {F : Type} [Field F] {Y w : ℕ} (R : Rotor F Y w) (Δ C t d B : ℕ)
local notation "I" => Case F 1 d B

private theorem enough : Short (requirement R Δ C t d B) := by
  have h := swept_bound R Δ C t d B
  exact requirement_bound R Δ C t d B (h.carryWidth (seats_bound d B).short h.growth)

private theorem work_bound : Total (work R Δ C t d B) := by
  have h := swept_bound R Δ C t d B
  have slots := (seats_bound (F := F) d B).short
  have gates : Short (fun _ : I => 2 ^ 0) := short_const 1
  have req := h.requests slots (p := fun _ => 0) gates
  have supply := ((control_bound R Δ C t d B).add (req.scale 24)).add (rebuild_bound R Δ C t d B)
  have inputs : Total (fun i : I => (Attachment.payload i.x i.y i.payload i.m).width) :=
    Case.Child.parent.payload
  have body := ((Cost.total supply).add (inputs.scale 4)).add (h.shrinkCost slots (copies t B))
  exact body.add (h.carryCost slots (p := fun _ => 0) gates h.growth)

end Reset

theorem resetRule (F : Type) [Field F] : ResetRule F := by
  intro y w Δ R κ hw hΔ hy hc cost
  let _ : NeZero w := ⟨hw.ne'⟩
  have hcost : (Fintype.card R.E : ℝ) ≤ κ * (2 ^ y : ℕ) * w := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using cost
  obtain ⟨t, s⟩ := BatchDescent.Restore.exists_slice Δ (2 ^ y) w hy hΔ
  refine ⟨Reset.factor R Δ t, by unfold Reset.factor; positivity, ?_⟩
  intro C d B hC
  exact Reset.output_of_control R Δ t κ C d B (Reset.work_bound R Δ C t d B)
    (Case.short_const 19) (Reset.enough R Δ C t d B)
    (fun i hi hk hd hr => Reset.transfer R Δ C t d B s hC hc hcost i hi hk hd hr)

end Unification.OmegaNetworks.Compression.Rounds.Contraction
end

/-! # Joint choice of concentration parameters and encoded contractions -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction

theorem restart_plan {k : Type} [Field k] [Finite k] (tag : Radix.WideTag k)
    (sync : Unification.OmegaNetworks.Compression.Prices.SharedPrice (AlgebraicClosure k)) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) :
    ∃ s : Plan, s.Fits ∧ 0 < s.v ∧ 0 < s.p ∧ (s.p : ℝ) ≤ s.v * (1 + δ / 3) ∧
      0 < s.b ∧ 0 < s.n ∧ 0 < s.K ∧ Nonempty (Window k s) ∧ ∀ d, ∃ K, 0 < K ∧ Restarts k s d K := by
  obtain ⟨s, hC, large, hs, hv, hp, gain, q⟩ := plan (subroundRule k) (resetRule k) tag hδ hd
    (Rounds.Input.terminalExponent localDegree 10) (localDegree + 2 * SphereScale.budget localDegree)
  exact ⟨s, hs, hv, hp, gain, q.unit, q.steps, q.overhead, makeWindow sync hs q.unit hC large, restarts hs q⟩

end Unification.OmegaNetworks.Compression.Rounds.Contraction
end

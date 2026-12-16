-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.CompressGroups
import Unification.OmegaNetworks.CompressKernels

/-! # Extending a listed function by fixed points -/

namespace Unification.OmegaNetworks.Compression.Routing
open Coloring

def lowerHalf (h : ℕ) : B h ↪ B (h + 1) := Fin.castLEEmb (by rw [pow_succ]; omega)

def inflate (h : ℕ) (x : (Perm h).obj) (a : B (h + 1)) : B (h + 1) :=
  if ha : a.val < 2 ^ h then lowerHalf h (x ⟨a, ha⟩) else a

end Unification.OmegaNetworks.Compression.Routing

/-!
# Local realization of a permutation

An input-dependent controller reads a permutation and an outer
selector. At each site it chooses a local kernel and a configuration
of the incident core slots. Every enabled slot names its opposite end.
A kernel also receives the incoming and outgoing exterior records.
-/

namespace Unification.OmegaNetworks.Compression.Transport

open Coloring

abbrev Site (h : ℕ) := B (h + 1)
abbrev Port (h p : ℕ) := Site h × B p
abbrev Data (W z : ℕ) := Fin W × Fin z → Bool
abbrev Channels (p z : ℕ) := B p × Fin z → Bool

/-- Enable flag, orientation bit, remote site and remote slot. -/
abbrev Command (h p : ℕ) := Format.pair .bit (.pair .bit (.pair (.addr (h + 1)) (.addr p)))
abbrev Controls (h p : ℕ) (A : Format) := Format.vec (h + 1) (.pair A (.vec p (Command h p)))
abbrev Orders (h p : ℕ) := Port h p → (Command h p).obj

variable {h p W z : ℕ}

def commands {A : Format} (c : (Controls h p A).obj) : Orders h p := fun i => (c i.1).2 i.2

def Enabled (a : Orders h p) : Finset (Port h p) := Finset.univ.filter (fun i => (a i).1)

def Valid (group : Port h p → ℕ) (a : Orders h p) : Prop :=
  ∀ i ∈ Enabled a, let j := (a i).2.2
    j ∈ Enabled a ∧ (a j).2.2 = i ∧ (a j).2.1 = !(a i).2.1 ∧ group j = group i

def Joins (a : Orders h p) (c : Site h → Channels p z) : Prop :=
  ∀ i ∈ Enabled a, let j := (a i).2.2
    ∀ t, c i.1 (i.2, t) = c j.1 (j.2, t)

abbrev KernelPins (A : Format) (p W z : ℕ) :=
  A.pins ⊕ (Fin W × Fin z) ⊕ (Fin W × Fin z) ⊕ (B p × Fin z)

structure System (F : Type) (h p W z : ℕ) where
  selector : Format
  config : Format
  dispatch : ((Perm h).pair selector).obj → (Controls h p config).obj
  group : Port h p → ℕ
  kernel : config.obj → Data W z → Data W z → Channels p z → F

namespace System

variable {F : Type} [Field F] (S : System F h p W z)

def localWeight (x : KernelPins S.config p W z → Bool) : F :=
  S.kernel (S.config.code.symm (x ∘ Sum.inl)) (fun i => x (.inr (.inl i)))
    (fun i => x (.inr (.inr (.inl i)))) (fun i => x (.inr (.inr (.inr i))))

def value (v : (Controls h p S.config).obj) (x y : Site h → Data W z)
    (c : Site h → Channels p z) : F :=
  ∏ i, S.kernel (v i).1 (x i) (y i) (c i)

open Classical in
def Correct (C : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (B h)) (x y : Site h → Data W z),
    (∀ t c, let v := S.dispatch (σ, t)
      S.value v x y c ≠ 0 → Valid S.group (commands v) ∧ (Enabled (commands v)).card ≤ C * W * 2 ^ h) ∧
    (if ∀ i, x i = y (Routing.inflate h σ i) then (1 : F) else 0) =
      ∑ t : S.selector.pins → Bool, ∑ c : Site h → Channels p z,
        let v := S.dispatch (σ, S.selector.code.symm t)
        S.value v x y c * (if Joins (commands v) c then 1 else 0)

end System

/-- Uniform bound on transported width; all control and local kernel
costs may depend on the chosen height ratio. -/
def LocalProtocol (F : Type) [Field F] : Prop :=
  ∃ C : ℕ, ∀ τ : ℝ, 0 < τ → ∃ p W D : ℕ, 4 ≤ W ∧ ∀ᶠ h : ℕ in Filter.atTop,
    ∃ b : ℕ, p + 22 ≤ b ∧ b ≤ h ∧ (b : ℝ) ≤ τ * h ∧ ∀ j : ℕ, j ≤ h →
      ∃ S : System F h p W (2 ^ j), S.Correct C ∧
        (∀ i, (Finset.univ.filter (fun k => S.group k = i)).card ≤ 2 ^ (b - 1)) ∧
        Cheap F (h + 1) (h + 1) ((Perm h).pair S.selector) (Controls h p S.config) S.dispatch D ∧
        Install.Weight F S.localWeight (2 ^ j * (100 + j) ^ D)

end Unification.OmegaNetworks.Compression.Transport

section
/-! # Exterior and summed-over variables of a controlled transport -/

namespace Unification.OmegaNetworks.Compression.Transport
open Coloring

abbrev raw (I : Type) [Fintype I] : Format := ⟨I → Bool, I, .refl _⟩
abbrev Packet (h W z : ℕ) := Format.vec (h + 1) (raw (Fin W × Fin z))
abbrev Buffer (h p z : ℕ) := Format.vec (h + 1) (raw (B p × Fin z))
abbrev input (h n : ℕ) := Tagged.inputs h (word n)
abbrev Exterior (h W z : ℕ) :=
  Format.pair .bit (.pair (Perm h) (.pair (Packet h W z) (Packet h W z)))

variable {F : Type} [Field F] {h n p W z : ℕ}

open Classical in
def Prepared (F : Type) [Field F] (f : Val (input h n) → (Exterior h W z).obj) : Prop :=
  ∀ x, let y := f x
    (y.1 = true → Function.Bijective y.2.1) ∧
    Tagged.tag F h (word n) x () =
      if y.1 = true ∧ ∀ i, y.2.2.1 i = y.2.2.2 (Routing.inflate h y.2.1 i) then 1 else 0

abbrev System.latent (S : System F h p W z) :=
  Format.pair (raw S.selector.pins) (Buffer h p z)

end Unification.OmegaNetworks.Compression.Transport
end

section
/-! # Simultaneous indirect reads of encoded data -/

namespace Unification.OmegaNetworks.Compression.Install.BNet

variable {F I J : Type} [Field F] [Fintype I] [Fintype J]
variable {f : (I → Bool) → (J → Bool)} {m : ℕ}

private theorem copiesFin (h : BNet F f m) (n : ℕ) :
    BNet F (fun (x : Fin n × I → Bool) (p : Fin n × J) =>
      f (fun j => x (p.1, j)) p.2) (n * m) := by
  induction n with
  | zero =>
    have hp := (BNet.id F (Fin 0 × I)).rename (.refl _) (Equiv.equivOfIsEmpty _ (Fin 0 × J))
    convert hp using 1
    · funext x p
      exact p.1.elim0
    · simp
  | succ n ih =>
    let e (M : Type) := (Equiv.sumProdDistrib (Fin n) (Fin 1) M).symm.trans
      (finSumFinEquiv.prodCongr (.refl M))
    have k := (h.rename (Equiv.uniqueProd I (Fin 1)).symm (Equiv.uniqueProd J (Fin 1)).symm)
    rw [Nat.succ_mul]
    convert (ih.parallel k).rename (e I) (e J) using 1
    funext x p
    obtain ⟨⟨i, j⟩ | ⟨i, j⟩, rfl⟩ := (e J).surjective p
    · simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rfl
    · rw [Fin.eq_zero i]
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rfl

theorem copies (h : BNet F f m) (P : Type) [Fintype P] :
    BNet F (fun (x : P × I → Bool) (p : P × J) => f (fun j => x (p.1, j)) p.2)
      (Fintype.card P * m) := by
  let e := (Fintype.equivFin P).symm
  convert (h.copiesFin _).rename (e.prodCongr (.refl I)) (e.prodCongr (.refl J)) using 1
  funext x p
  simp

end Unification.OmegaNetworks.Compression.Install.BNet

end

section
/-!
# Reading a fixed address table at every slot

The table converts a remote site and slot into its address inside its
transport group. One simultaneous indirect read suffices for each bit.
-/

namespace Unification.OmegaNetworks.Compression.Install.BNet

open Coloring

theorem table (F I K J : Type) [Field F] [Fintype I] [Fintype J] [Fintype K] (n : ℕ)
    (hi : Fintype.card I = 2 ^ n) (hk : Fintype.card K = n)
    (f : (K → Bool) → J → Bool) :
    BNet F (fun (x : I × K → Bool) (z : I × J) => f (fun k => x (z.1, k)) z.2)
      (100000 * 2 ^ n * (1 + n) ^ 3 * (1 + Fintype.card J)) := by
  classical
  let i : B n ≃ I := Fintype.equivOfCardEq (by simp [hi])
  let k : slots (word n) ≃ K := Fintype.equivOfCardEq (by simp [hk])
  let fill (x : I × K → Bool) (z : J × (B n ⊕ (B n × slots (word n)))) :=
    Sum.elim (fun l => f ((Control.decode n).symm l ∘ k.symm) z.1)
      (fun p => x (i p.1, k p.2)) z.2
  have dep : Depends fill 1 := by
    rintro ⟨j, l | ⟨l, b⟩⟩
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
    · exact ⟨{(i l, k b)}, by simp, fun _ _ e => e _ (by simp)⟩
  let e := (Equiv.prodComm J (B n)).trans (i.prodCongr (.refl J))
  have net := ((dep.bnet F).comp ((Control.read_net F n).copies J)).rename (.refl _) e
  convert net.mono (n := 100000 * 2 ^ n * (1 + n) ^ 3 * (1 + Fintype.card J)) (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, card_slots, wd_word,
      hi, hk, localCost]
    ring_nf
    omega) using 1
  funext x ⟨l, j⟩
  change f (fun t => x (l, t)) j =
    f ((Control.decode n).symm (Control.decode n (fun r => x (i (i.symm l), k r))) ∘ k.symm) j
  simp [Function.comp_def]

end Unification.OmegaNetworks.Compression.Install.BNet
end

section
/-!
# Weighted outputs with hidden variables

Duplicate the exterior and hidden bits for the weight and output
circuits. A trace sums over the hidden bits once.
-/

namespace Unification.OmegaNetworks.Compression.Transport

open Coloring Install

variable {F : Type} [Field F] {m n : ℕ}

private theorem free (a : Wire) : Net F .unit a (fun _ _ => 1) (wd a) := by
  induction a with
  | bit => exact .table _ _ _ (by decide)
  | unit => exact .empty
  | pair a b ih hj =>
    change Net F .unit (.pair a b) _ (wd a + wd b)
    simpa only [one_mul] using (ih.par hj).pre (Rewire.unit' .unit)

private theorem project {a b c : Wire}
    {f : Val (.pair a b) → F} {g : Val (.pair a b) → Val c}
    (hf : Net F (.pair a b) .unit (fun x _ => f x) m) (hg : DNet F (.pair a b) c g n) :
    ∃ v ≤ wd a + 2 * wd b + m + n,
      Net F a c (fun x y => ∑ z : Val b, if g (x, z) = y then f (x, z) else 0) v := by
  obtain ⟨u, hu, H⟩ := DNet.dup F (.pair a b)
  obtain ⟨w, hw, G⟩ := hg
  have h := (H.comp (G.par hf)).post (.unit' c)
  have ht := ((h.par (free (F := F) b)).pre (.unit' _)).trace
  refine ⟨u + (w + m) + wd b, by simp only [wd] at hu; omega, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    mul_one] using ht

def Weighted (F : Type) [Field F] (A : Format) (f : A.obj → F) (m : ℕ) : Prop :=
  Weight F (f ∘ A.code.symm) m

theorem Weighted.pre {A D : Format} {f : A.obj → D.obj} {g : D.obj → F}
    (hg : Weighted F D g n) (hf : Circuit F A D f m) : Weighted F A (g ∘ f) (m + n) := by
  simpa only [Weighted, Function.comp_def, Equiv.symm_apply_apply] using BNet.weight hf hg

private noncomputable def names (I : Type) [Fintype I] : I ≃ slots (word (Fintype.card I)) :=
  Fintype.equivOfCardEq (by simp)

open Classical in
theorem emit (G : Grid) {h t s : ℕ} (L : Format) [Fintype L.obj]
    {f : Val (input h t) × L.obj → F} {g : Val (input h t) × L.obj → G.Ports → Bool}
    (hf : Weighted F (.pair (.wire (input h t)) L) f m)
    (hg : Circuit F (.pair (.wire (input h t)) L) (raw G.Ports) g n)
    (hv : ∀ x z, f (x, z) ≠ 0 → G.Valid s (g (x, z)))
    (he : ∀ x, Tagged.tag F h (word t) x () = ∑ z, f (x, z) * G.close F (g (x, z))) :
    ∃ v ≤ wd (input h t) + 2 * L.width + m + n, G.Open F h t v s := by
  let a := input h t
  let b := word L.width
  let c := word (Fintype.card G.Ports)
  let i : L.pins ≃ slots b := names L.pins
  let j : G.Ports ≃ slots c := names G.Ports
  let e : Val b ≃ L.obj :=
    ((bits b).trans (Equiv.arrowCongr i.symm (.refl _))).trans L.code.symm
  let out (x : Val (.pair a b)) := (bits c).symm (g (x.1, e x.2) ∘ j.symm)
  have ho (x : Val (.pair a b)) : bits c (out x) ∘ j = g (x.1, e x.2) := by
    simp [out, Function.comp_def]
  let d := (Equiv.refl (slots a)).sumCongr i
  have eqn (x : Val (.pair a b)) :
      (Format.pair (.wire a) L).code.symm (bits (.pair a b) x ∘ d) = (x.1, e x.2) := by
    apply Prod.ext
    · exact (bits a).symm_apply_apply x.1
    · rfl
  obtain ⟨u, hu, H⟩ := hf (.pair a b) d
  have H' : Net F (.pair a b) .unit (fun x _ => f (x.1, e x.2)) u := by
    convert H using 1
    funext x _
    exact congrArg f (eqn x).symm
  have V : DNet F (.pair a b) c out n := by
    convert hg (.pair a b) c d j using 1
    funext x
    change _ = (bits c).symm (g ((Format.pair (.wire a) L).code.symm _) ∘ j.symm)
    rw [eqn]
  obtain ⟨v, hle, hnet⟩ := project H' V
  refine ⟨v, ?_, c, j, _, hnet, ?_, ?_⟩
  · simp only [a, b, wd_word] at hle
    omega
  · intro x y hy
    by_contra ha
    apply hy
    apply Finset.sum_eq_zero
    intro z _
    split
    · rename_i hz
      by_contra! hn
      rw [← hz, ho] at ha
      exact ha (hv x _ hn)
    · rfl
  · intro x
    rw [he, ← e.sum_comp]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ho]

end Unification.OmegaNetworks.Compression.Transport
end

section
/-! # Evaluating the controller and the local kernel weights -/

namespace Unification.OmegaNetworks.Compression.Transport.System
open Coloring Install

variable {F : Type} [Field F] {h p W z n m v : ℕ} (S : System F h p W z)

abbrev terminals := (Controls h p S.config).pair (Buffer h p z)
abbrev frame := (Exterior h W z).pair S.terminals
abbrev args (n : ℕ) := (Format.wire (input h n)).pair S.latent

def configure (prep : Val (input h n) → (Exterior h W z).obj) (a : (S.args n).obj) :
    S.frame.obj :=
  (prep a.1, S.dispatch ((prep a.1).2.1, S.selector.code.symm a.2.1), a.2.2)

def coeff (x : S.frame.obj) : F :=
  if x.1.1 then S.value x.2.1 x.1.2.2.1 x.1.2.2.2 x.2.2 else 0

private abbrev before := (Exterior h W z).pair S.latent
private abbrev call := (Perm h).pair S.selector

theorem configure_net {prep : Val (input h n) → (Exterior h W z).obj}
    (hf : Circuit F (.wire (input h n)) (Exterior h W z) prep m)
    (hd : Circuit F S.call (Controls h p S.config) S.dispatch v) :
    Circuit F (S.args n) S.frame (S.configure prep)
      (m + v + 20 * (S.frame.width + S.latent.width + S.call.width)) := by
  have init := hf.par (Circuit.id F S.latent)
  have get := Circuit.project (F := F) (A := S.before) (D := S.call)
    (f := fun x => (x.1.2.1, S.selector.code.symm x.2.1))
    (Sum.elim (fun i => .inl (.inr (.inl i))) (fun j => .inr (.inl j))) (by
      rintro x (i | j)
      · rfl
      · exact congrFun (S.selector.code.apply_symm_apply x.2.1) j)
  have left := Circuit.project (F := F) (A := S.before) (D := Exterior h W z)
    (f := Prod.fst) Sum.inl (fun _ _ => rfl)
  have right := Circuit.project (F := F) (A := S.before) (D := Buffer h p z)
    (f := fun x => x.2.2) (fun i => .inr (.inr i)) (fun _ _ => rfl)
  apply (init.comp (left.pair ((get.comp hd).pair right))).mono
  simp only [Format.width_pair]
  omega

private abbrev Queries := Unit ⊕ (Site h × KernelPins S.config p W z)

private def source : S.Queries → S.frame.pins
  | .inl _ => .inl (.inl ())
  | .inr (i, .inl j) => .inr (.inl (i, .inl j))
  | .inr (i, .inr (.inl j)) => .inl (.inr (.inr (.inl (i, j))))
  | .inr (i, .inr (.inr (.inl j))) => .inl (.inr (.inr (.inr (i, j))))
  | .inr (i, .inr (.inr (.inr j))) => .inr (.inr (i, j))

omit [Field F] in
private theorem queries_le : Fintype.card S.Queries ≤ S.frame.width := by
  simp only [Queries, KernelPins, Format.width, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_unit, Fintype.card_fin]
  ring_nf
  omega

theorem coeff_net (hS : Weight F S.localWeight m) :
    Weighted F S.frame S.coeff (3 * S.frame.width + 16 + 2 ^ (h + 1) * m) := by
  have flag := Weight.dense F Unit (fun x => if x () then 1 else 0)
  have net := (flag.parallel (hS.prod (h + 1))).pull S.source
  have hw : S.frame.width + 2 * Fintype.card S.Queries + (8 * 2 ^ 1 + 2 ^ (h + 1) * m) ≤
      3 * S.frame.width + 16 + 2 ^ (h + 1) * m := by
    have := S.queries_le
    omega
  unfold Weighted
  convert net.mono hw using 1
  funext x
  simp only [ite_mul, one_mul, zero_mul, Function.comp_apply]
  rfl

end Unification.OmegaNetworks.Compression.Transport.System
end

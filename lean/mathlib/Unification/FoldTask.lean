import Unification.FoldEntrain

/-! A disturbance is revealed after a population has been recruited.
What must it be able to do, across all possible disturbances?
An action can be acceptable in several situations. -/

namespace FoldTask

variable {X H A Y C O I B : Type*}

/-- A response state can be shared precisely when, for each later
challenge, the entire group sharing it admits a common action. -/
theorem shared (state : X → Y) (ok : X → H → A → Prop) :
    (∃ act : Y → H → A, ∀ x h, ok x h (act (state x) h)) ↔
    ∀ y h, ∃ a, ∀ x, state x = y → ok x h a := by
  constructor
  · rintro ⟨act, works⟩ y h
    refine ⟨act y h, ?_⟩
    rintro x rfl
    exact works x h
  · intro all
    choose act works using all
    exact ⟨act, fun x h => works (state x) h x rfl⟩

/-- During acquisition the same rule receives a stream determined
by x. After d contacts it must answer any h, from any initial state.
The test requires only one seed and no autonomous prediction. -/
theorem after_contact (feed : X → ℕ → O) (ok : X → H → A → Prop)
    {u : (I → B) → O → I → B} {rank : I → ℕ} {d : ℕ}
    (locality : FoldEntrain.layered u rank) (depth : ∀ i, rank i < d) (seed : I → B) :
    (∃ act : (I → B) → H → A, ∀ x z h,
      ok x h (act (FoldEntrain.listen u (feed x) z d) h)) ↔
    ∀ y h, ∃ a, ∀ x, FoldEntrain.listen u (feed x) seed d = y → ok x h a := by
  rw [← shared (fun x => FoldEntrain.listen u (feed x) seed d) ok]
  constructor
  · rintro ⟨act, works⟩
    exact ⟨act, fun x h => works x seed h⟩
  · rintro ⟨act, works⟩
    refine ⟨act, ?_⟩
    intro x z h
    have eq : FoldEntrain.listen u (feed x) z d = FoldEntrain.listen u (feed x) seed d :=
      funext fun i => FoldEntrain.forget locality _ _ _ _ i (depth i)
    rw [eq]
    exact works x h

/-- The possible labels must fit a family of complete response plans
covering all situations. No restriction is placed on the decoder.
The bound counts active labels, independently of implementation cost. -/
theorem capacity [Nonempty A] (ok : X → H → A → Prop) (C : Type*) :
    (∃ (write : X → C) (act : C → H → A), ∀ x h, ok x h (act (write x) h)) ↔
    ∃ plan : X → H → A, (∀ x h, ok x h (plan x h)) ∧ Nonempty (Set.range plan ↪ C) := by
  classical
  constructor
  · rintro ⟨write, act, works⟩
    let plan := fun x => act (write x)
    let pick := fun p : Set.range plan => write (Classical.choose p.property)
    have right (p : Set.range plan) : act (pick p) = p.val :=
      Classical.choose_spec p.property
    refine ⟨plan, works, ⟨⟨pick, ?_⟩⟩⟩
    intro p q eq
    exact Subtype.ext ((right p).symm.trans ((congrArg act eq).trans (right q)))
  · rintro ⟨plan, works, ⟨emb⟩⟩
    let fallback := fun (_ : C) (_ : H) => Classical.arbitrary A
    refine ⟨fun x => emb (Set.rangeFactorization plan x),
      Function.extend emb Subtype.val fallback, ?_⟩
    intro x h
    rw [emb.injective.extend_apply Subtype.val fallback (Set.rangeFactorization plan x)]
    exact works x h

/-- With a unique correct action the minimum number of labels is
exactly the number of distinct rows of the response table. -/
theorem exact_capacity [Nonempty A] (target : X → H → A) (C : Type*) :
    (∃ (write : X → C) (act : C → H → A), ∀ x h, act (write x) h = target x h) ↔
    Nonempty (Set.range target ↪ C) := by
  rw [capacity (fun x h a => a = target x h) C]
  constructor
  · rintro ⟨plan, agrees, fits⟩
    have eq : plan = target := funext fun x => funext (agrees x)
    rwa [eq] at fits
  · exact fun fits => ⟨target, fun _ _ => rfl, fits⟩

end FoldTask

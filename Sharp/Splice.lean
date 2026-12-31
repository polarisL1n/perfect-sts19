import First.Branching

/-!
# The colour-preserving star product at two vertices

Delete a vertex in each factor and join the two exposed edges of each
colour. The projection to either factor recovers every step that starts
on that side, including a step crossing the cut.
-/

open Sum
open scoped Classical

universe u v

namespace Seed.Triple.Star

abbrev Rest {X : Type u} (p : X) := {x : X // x ≠ p}
abbrev Join {X : Type u} {Y : Type v} (p : X) (q : Y) := Rest p ⊕ Rest q

variable {X : Type u} {Y : Type v} (S : Triple X) (T : Triple Y) (p : X) (q : Y)

def port (i : Colour) : Rest p := ⟨S.mate i p, S.ne i p⟩

def project : Join p q → X
  | inl x => x.val
  | inr _ => p

noncomputable def go (i : Colour) (x : Rest p) : Join p q :=
  if e : S.mate i x.val = p then inr (port T q i)
  else inl ⟨S.mate i x.val,e⟩

noncomputable def step (i : Colour) : Join p q → Join p q
  | inl x => go S T p q i x
  | inr y => (go T S q p i y).swap

theorem step_swap (i : Colour) (z : Join p q) :
    step T S q p i z.swap = (step S T p q i z).swap := by
  cases z <;> simp [step]

theorem step_project (i : Colour) (x : Rest p) :
    project p q (step S T p q i (inl x)) = S.mate i x.val := by
  by_cases e : S.mate i x.val = p <;> simp [step,go,e,project]

theorem step_same (i : Colour) (x : Rest p) (e : S.mate i x.val ≠ p) :
    step S T p q i (inl x) = inl ⟨S.mate i x.val,e⟩ := by
  simp [step,go,e]

theorem step_cross (i : Colour) (x : Rest p) (e : S.mate i x.val = p) :
    step S T p q i (inl x) = inr (port T q i) := by
  simp [step,go,e]

theorem step_port (i : Colour) :
    step S T p q i (inl (port S p i)) = inr (port T q i) :=
  step_cross S T p q i _ (S.inv i p)

theorem step_left_inv (i : Colour) (x : Rest p) :
    step S T p q i (step S T p q i (inl x)) = inl x := by
  by_cases h : S.mate i x.val = p
  · have eq : port S p i = x := Subtype.ext (by
      change S.mate i p = _
      exact (congrArg (S.mate i) h.symm).trans (S.inv i x.val))
    rw [step_cross S T p q i x h]
    have e := step_port T S q p i
    change (go T S q p i _).swap = _
    change go T S q p i _ = _ at e
    rw [e,eq]
    rfl
  · rw [step_same S T p q i x h]
    have hn : S.mate i (S.mate i x.val) ≠ p := by rw [S.inv i _]; exact x.property
    rw [step_same S T p q i _ hn]
    exact congrArg inl (Subtype.ext (S.inv i x.val))

theorem step_inv (i : Colour) : Function.Involutive (step S T p q i) := by
  rintro (x|y)
  · exact step_left_inv S T p q i x
  · apply (show Function.LeftInverse Sum.swap (Sum.swap : Join p q → Join q p) from by
      intro z; cases z <;> rfl).injective
    rw [← step_swap,← step_swap]
    exact step_left_inv T S q p i y

theorem step_ne (i : Colour) (z : Join p q) : step S T p q i z ≠ z := by
  rintro e
  cases z with
  | inl x =>
    have := step_project S T p q i x
    rw [e] at this
    exact S.ne i _ this.symm
  | inr y =>
    have u := congrArg Sum.swap e
    rw [← step_swap] at u
    have := step_project T S q p i y
    rw [show step T S q p i (inl y) = inl y from u] at this
    exact T.ne i _ this.symm

theorem step_diff {i j : Colour} (h : i ≠ j) (z : Join p q) :
    step S T p q i z ≠ step S T p q j z := by
  rintro e
  cases z with
  | inl x =>
    have a := congrArg (project p q) e
    rw [step_project,step_project] at a
    exact S.disjoint h _ a
  | inr y =>
    have a := congrArg Sum.swap e
    rw [← step_swap,← step_swap] at a
    change step T S q p i (inl y) = step T S q p j (inl y) at a
    have b := congrArg (project q p) a
    rw [step_project,step_project] at b
    exact T.disjoint h _ b

noncomputable def splice : Triple (Join p q) where
  mate := step S T p q
  inv := step_inv S T p q
  ne := step_ne S T p q
  disjoint := step_diff S T p q

theorem size_rest [Finite X] : Nat.card (Rest p) + 1 = Nat.card X := by
  have h := Set.ncard_add_ncard_compl ({p} : Set X)
  rw [Set.ncard_singleton, Nat.add_comm, ← Nat.card_coe_set_eq] at h
  exact h

theorem size [Finite X] [Finite Y] :
    Nat.card (Join p q) + 2 = Nat.card X + Nat.card Y := by
  have a := size_rest p
  have b := size_rest q
  rw [Nat.card_sum]
  omega

end Seed.Triple.Star

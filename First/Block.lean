import PerfectSTS19.Obstructions

/-!
# The first exterior block

We extend exactly the partial links in PerfectSTS19.Seed. A support is
closed when every vertex has a known partner at each of the two points.
The three new points must be distinct and use three previously free pairs.
-/

open Sum
open scoped Classical

universe u

namespace Seed.Triple

variable {X : Type u} (S : Triple X)

/-- Each pair of exterior points in T is still free. -/
def Free (T : Set X) : Prop := ∀ x ∈ T, ∀ i, S.mate i x ∉ T

/-- The three orientations and both edge directions of one new block. -/
def Added (T : Set X) : Point X → Point X → Point X → Prop
  | inr x, inr y, inr z => x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ T = {x,y,z}
  | _, _, _ => False

def After (T : Set X) (p : Point X) (U : Set (Point X)) : Prop :=
  ∀ v ∈ U, ∃ w ∈ U, S.link p v w ∨ Added T p v w

def Extend (T : Set X) : Prop :=
  ∀ p q : Point X, p ≠ q → ∀ U : Set (Point X), U.Nonempty →
    S.After T p U → S.After T q U → Nat.card X ≤ U.ncard

def proposal (x : X) (i j k : Colour) : Set X :=
  {x,S.mate i (S.mate j x),S.mate i (S.mate k x)}

def Flag (T : Set X) (x : X) (i : Colour) : Prop :=
  ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ T = S.proposal x i j k

variable {S} {T : Set X} {U : Set (Point X)} {p : Point X}
  {i j k : Colour} {x y : X}

theorem After.away (h : S.After T p U) : p ∉ U := by
  intro hp
  obtain ⟨w,_,he⟩ := h p hp
  cases p <;> cases w <;> simp [link, Added, S.ne] at he

theorem After.centre (h : S.After T (inl i) U) : S.ClosedAt (inl i) U := by
  intro v hv
  obtain ⟨w,hw,he⟩ := h _ hv
  exact ⟨w,hw,he.resolve_right (by cases v <;> cases w <;> simp [Added])⟩

theorem After.edge (h : S.After T (inr x) U) (hi : inl i ∈ U) :
    inr (S.mate i x) ∈ U := by
  obtain ⟨w,hw,he⟩ := h _ hi
  cases w with
  | inl j => simp [link,Added] at he
  | inr y =>
    have e : S.mate i x = y := he.resolve_right (by simp [Added])
    exact e.symm ▸ hw

theorem After.of_outside (h : S.After T (inr x) U) (ht : x ∉ T) :
    S.ClosedAt (inr x) U := by
  intro v hv
  obtain ⟨w,hw,he⟩ := h _ hv
  refine ⟨w,hw,he.resolve_right ?_⟩
  cases v <;> cases w <;> simp only [Added] <;> try exact id
  rintro ⟨_,_,_,rfl⟩
  exact ht (by simp)

/-- Both links of a pair in the new triple are unchanged away from
the pair. A support at a point never contains the point itself. -/
theorem After.of_pair (h : S.After T (inr x) U) (hy : y ∈ T)
    (hne : x ≠ y) (hu : inr y ∉ U) : S.ClosedAt (inr x) U := by
  intro v hv
  obtain ⟨w,hw,he⟩ := h _ hv
  refine ⟨w,hw,he.resolve_right ?_⟩
  cases v <;> cases w <;> simp only [Added] <;> try exact id
  rintro ⟨_,_,_,rfl⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact hne rfl
  · exact hu hv
  · exact hu hw

end Seed.Triple

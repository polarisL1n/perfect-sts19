import PerfectSTS19.Perfect
import Mathlib.Data.Fintype.Sum

/-!
# The blocks meeting a distinguished block

This auxiliary theory has no dependency on the search code. The three centre
points are the colours. The other points have an arbitrary type X. A support
is closed at p when every one of its vertices has a partner in the support
via a known triple through p. Incomplete links are allowed.
-/

open Sum SimpleGraph
open scoped Classical

universe u

namespace Seed

abbrev Colour := Fin 3
abbrev Point (X : Type u) := Colour ⊕ X

/-- The three disjoint 1-factors on the exterior vertices. -/
structure Triple (X : Type u) where
  mate : Colour → X → X
  inv : ∀ i, Function.Involutive (mate i)
  ne : ∀ i x, mate i x ≠ x
  disjoint : ∀ {i j}, i ≠ j → ∀ x, mate i x ≠ mate j x

/-- Any fourth colour is one of the first three. -/
theorem three : ∀ i j k : Colour, i ≠ j → i ≠ k → j ≠ k →
    ∀ l : Colour, l = i ∨ l = j ∨ l = k := by decide +kernel

theorem small_four {A : Type*} (a b c d : A) : ({a,b,c,d} : Set A).ncard ≤ 4 := by
  have h₁ := Set.ncard_insert_le a ({b,c,d} : Set A)
  have h₂ := Set.ncard_insert_le b ({c,d} : Set A)
  have h₃ := Set.ncard_insert_le c ({d} : Set A)
  rw [Set.ncard_singleton] at h₃
  omega

namespace Triple

variable {X : Type u} (S : Triple X)

def pair {i j : Colour} (h : i ≠ j) : MatchingPair X where
  f := S.mate i
  g := S.mate j
  fi := S.inv i
  gi := S.inv j
  fn := S.ne i
  gn := S.ne j
  sep := S.disjoint h

/-- The seed consists exactly of the centre triple and the triples given
by the three matchings. The first argument chooses the link. -/
def link : Point X → Point X → Point X → Prop
  | inl i, inl j, inl k => i ≠ j ∧ i ≠ k ∧ j ≠ k
  | inl i, inr x, inr y => S.mate i x = y
  | inr x, inl i, inr y => S.mate i x = y
  | inr x, inr y, inl i => S.mate i x = y
  | _, _, _ => False

def ClosedAt (p : Point X) (U : Set (Point X)) : Prop :=
  ∀ v ∈ U, ∃ w ∈ U, S.link p v w

def Large (p q : Point X) : Prop :=
  ∀ U : Set (Point X), U.Nonempty → S.ClosedAt p U → S.ClosedAt q U →
    Nat.card X ≤ U.ncard

/-- Every nonempty simultaneous support has at least the full cycle length. -/
def NoShort : Prop := ∀ p q : Point X, p ≠ q → S.Large p q

def Hamilton : Prop :=
  ∀ i j : Colour, ∀ h : i ≠ j, (S.pair h).graph.Connected

/-- The three edges of a triangle necessarily have distinct colours. -/
def TriangleFree : Prop :=
  ∀ i j k : Colour, i ≠ j → i ≠ k → j ≠ k → ∀ x, S.mate i (S.mate j x) ≠ S.mate k x

def neighbours (x : X) : Set X := Set.range (fun i => S.mate i x)

/-- Distinct vertices have distinct open neighbourhoods. -/
def TwinFree : Prop := Function.Injective S.neighbours

variable {S} {U : Set (Point X)} {i j k : Colour} {x y : X} {p q : Point X}

theorem Large.symm (h : S.Large p q) : S.Large q p := fun T ht hb ha => h T ht ha hb

theorem ClosedAt.away (h : S.ClosedAt p U) : p ∉ U := by
  intro hp
  obtain ⟨w,_,he⟩ := h p hp
  cases p <;> cases w <;> simp [link, S.ne] at he

theorem ClosedAt.centre (h : S.ClosedAt (inl i) U) (hj : inl j ∈ U) :
    ∃ k, inl k ∈ U ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨k,hk,he⟩ := h _ hj
  cases k with
  | inl k => exact ⟨k,hk,he⟩
  | inr z => exact False.elim he

theorem ClosedAt.mate (h : S.ClosedAt (inl i) U) (hx : inr x ∈ U) :
    inr (S.mate i x) ∈ U := by
  obtain ⟨v,hv,he⟩ := h _ hx
  cases v with
  | inl j => exact False.elim he
  | inr y =>
    change S.mate i x = y at he
    exact he.symm ▸ hv

theorem ClosedAt.edge (h : S.ClosedAt (inr x) U) (hi : inl i ∈ U) :
    inr (S.mate i x) ∈ U := by
  obtain ⟨v,hv,he⟩ := h _ hi
  cases v with
  | inl j => exact False.elim he
  | inr y =>
    change S.mate i x = y at he
    exact he.symm ▸ hv

theorem ClosedAt.colour (h : S.ClosedAt (inr x) U) (hy : inr y ∈ U) :
    ∃ i, inl i ∈ U ∧ S.mate i x = y := by
  obtain ⟨v,hv,he⟩ := h _ hy
  cases v with
  | inl i => exact ⟨i,hv,he⟩
  | inr z => exact False.elim he

theorem ClosedAt.some_colour (h : S.ClosedAt (inr x) U) (hu : U.Nonempty) :
    ∃ i, inl i ∈ U := by
  obtain ⟨v,hv⟩ := hu
  cases v with
  | inl i => exact ⟨i,hv⟩
  | inr y =>
    obtain ⟨i,hi,_⟩ := h.colour hv
    exact ⟨i,hi⟩

theorem cover (hij : i ≠ j) (hc : (S.pair hij).graph.Connected)
    (T : Set X) (ht : T.Nonempty) (hf : ∀ a ∈ T, S.mate i a ∈ T ∧ S.mate j a ∈ T) :
    T = Set.univ := by
  obtain ⟨a,ha⟩ := ht
  exact Set.eq_univ_of_forall fun b =>
    (S.pair hij).closed_reachable hf ha (hc.preconnected a b)

theorem centres [Finite X] [Nonempty X] (hij : i ≠ j) :
    S.Large (inl i) (inl j) ↔ (S.pair hij).graph.Connected := by
  constructor
  · intro h
    apply (S.pair hij).connected_iff_noSmallClosed.mpr
    intro T ht ht'
    let L := (inr : X → Point X)
    have hcl : ∀ l, (∀ a ∈ T, S.mate l a ∈ T) → S.ClosedAt (inl l) (L '' T) := by
      rintro l hl _ ⟨a,ha,rfl⟩
      exact ⟨inr (S.mate l a),⟨_,hl a ha,rfl⟩,rfl⟩
    have hle := h _ (ht'.image L) (hcl i fun a ha => (ht a ha).1)
      (hcl j fun a ha => (ht a ha).2)
    rw [Set.ncard_image_of_injective _ (show Function.Injective L from Sum.inr_injective)] at hle
    have : 0 < Nat.card X := Nat.card_pos_iff.mpr ⟨inferInstance,inferInstance⟩
    omega
  · intro h T ht hi hj
    have he : ∀ k, inl k ∉ T := by
      intro k hk
      obtain ⟨l,hl,hik,hil,hkl⟩ := hi.centre hk
      rcases three i k l hik hil hkl j with e | e | e
      · exact hij e.symm
      · exact hj.away (e.symm ▸ hk)
      · exact hj.away (e.symm ▸ hl)
    let R : Set X := {a | inr a ∈ T}
    have hn : R.Nonempty := by
      obtain ⟨v,hv⟩ := ht
      cases v with
      | inl k => exact (he k hv).elim
      | inr x => exact ⟨x,hv⟩
    have hr : R = Set.univ := cover hij h R hn fun _ ha => ⟨hi.mate ha,hj.mate ha⟩
    have hs : (inr : X → Point X) '' R ⊆ T := by rintro _ ⟨a,ha,rfl⟩; exact ha
    let := Fintype.ofFinite X
    have hle := Set.ncard_le_ncard hs
    rw [Set.ncard_image_of_injective _ Sum.inr_injective,hr,Set.ncard_univ] at hle
    exact hle

end Triple
end Seed

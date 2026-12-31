import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Set.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Block systems and Steiner operations

There is no order restriction. Blocks form a set, so repeated blocks cannot be
used to change uniqueness. No finite search representation appears here.
-/

open Finset
open scoped Classical

universe u

/-- A system of three-element blocks, covering every distinct pair exactly once. -/
structure SteinerTripleSystem (V : Type u) where
  blocks : Set (Finset V)
  size : ∀ B ∈ blocks, B.card = 3
  pair : ∀ x y : V, x ≠ y → ∃! B : Finset V, B ∈ blocks ∧ x ∈ B ∧ y ∈ B

/-- An idempotent commutative quasigroup with involutive translations. -/
structure SteinerOperation (V : Type u) where
  op : V → V → V
  idem : ∀ x, op x x = x
  comm : ∀ x y, op x y = op y x
  inv : ∀ x y, op x (op x y) = y

namespace SteinerTripleSystem

variable {V : Type u} (S : SteinerTripleSystem V) {x y z : V}

theorem existsUnique_third (h : x ≠ y) :
    ∃! z : V, z ≠ x ∧ z ≠ y ∧ ({x,y,z} : Finset V) ∈ S.blocks := by
  obtain ⟨B, ⟨hb,hx,hy⟩, hu⟩ := S.pair x y h
  have hs : ({x,y} : Finset V) ⊆ B := by simp [insert_subset_iff, hx, hy]
  have hc : (B \ {x,y}).card = 1 := by
    rw [card_sdiff_of_subset hs, S.size _ hb, card_pair h]
  obtain ⟨z,hz⟩ := card_eq_one.mp hc
  have hm : z ∈ B \ {x,y} := by rw [hz]; exact mem_singleton_self _
  have hn : z ≠ x ∧ z ≠ y := by simpa using (mem_sdiff.mp hm).2
  have he : ({x,y,z} : Finset V) = B := by
    have hu' := sdiff_union_of_subset hs
    rw [hz] at hu'
    refine Eq.trans ?_ hu'
    ext p
    simp
    tauto
  refine ⟨z, ⟨hn.1,hn.2,he.symm ▸ hb⟩, ?_⟩
  rintro w ⟨hwx,hwy,hw⟩
  have he' := hu {x,y,w} ⟨hw,by simp,by simp⟩
  have hwB : w ∈ B := by rw [← he']; simp
  have hd : w ∈ B \ {x,y} := mem_sdiff.mpr ⟨hwB,by simp [hwx,hwy]⟩
  rw [hz] at hd
  exact mem_singleton.mp hd

/-- The third point of the unique block. The diagonal is fixed by convention. -/
noncomputable def third (x y : V) : V :=
  if h : x ≠ y then (S.existsUnique_third h).exists.choose else x

@[simp] theorem third_self (x : V) : S.third x x = x := by simp [third]

theorem third_spec (h : x ≠ y) :
    S.third x y ≠ x ∧ S.third x y ≠ y ∧ ({x,y,S.third x y} : Finset V) ∈ S.blocks := by
  rw [third, dite_eq_left h]
  exact (S.existsUnique_third h).exists.choose_spec

theorem third_eq (h : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hb : ({x,y,z} : Finset V) ∈ S.blocks) : S.third x y = z :=
  (S.existsUnique_third h).unique (S.third_spec h) ⟨hzx,hzy,hb⟩

theorem third_comm (x y : V) : S.third x y = S.third y x := by
  by_cases h : x = y
  · rw [h]
  obtain ⟨a,b,c⟩ := S.third_spec (Ne.symm h)
  exact S.third_eq h b a (by rw [insert_comm]; exact c)

@[simp] theorem third_inv (x y : V) : S.third x (S.third x y) = y := by
  by_cases h : x = y
  · subst y; simp
  obtain ⟨a,b,c⟩ := S.third_spec h
  apply S.third_eq a.symm (Ne.symm h) b.symm
  simpa only [pair_comm (S.third x y) y] using c

theorem block_iff (h : x ≠ y) :
    ({x,y,z} : Finset V) ∈ S.blocks ↔ S.third x y = z := by
  refine ⟨fun hb => ?_, fun he => he ▸ (S.third_spec h).2.2⟩
  have hc := S.size _ hb
  apply S.third_eq h _ _ hb
  · intro e
    rw [e, pair_comm y x, insert_idem, card_pair h] at hc
    contradiction
  · intro e
    rw [e, pair_eq_singleton, card_pair h] at hc
    contradiction

theorem block_eq {B : Finset V} (h : x ≠ y) (hb : B ∈ S.blocks)
    (hx : x ∈ B) (hy : y ∈ B) : B = {x,y,S.third x y} :=
  (S.pair x y h).unique ⟨hb,hx,hy⟩ ⟨(S.third_spec h).2.2,by simp,by simp⟩

noncomputable def operation : SteinerOperation V where
  op := S.third
  idem := S.third_self
  comm := S.third_comm
  inv := S.third_inv

end SteinerTripleSystem

namespace SteinerOperation

variable {V : Type u} (Q : SteinerOperation V) {x y : V}

theorem different (h : x ≠ y) : Q.op x y ≠ x ∧ Q.op x y ≠ y := by
  constructor
  · intro he
    exact h ((Q.idem x).symm.trans ((congrArg (Q.op x) he.symm).trans (Q.inv x y)))
  · intro he
    have e := (Q.comm y x).trans he
    exact h ((Q.inv y x).symm.trans ((congrArg (Q.op y) e).trans (Q.idem y)))

def triples : Set (Finset V) :=
  {B | ∃ a b, a ≠ b ∧ B = {a,b,Q.op a b}}

theorem triples_size (B : Finset V) (hB : B ∈ Q.triples) : B.card = 3 := by
  obtain ⟨a,b,h,rfl⟩ := hB
  obtain ⟨ha,hb⟩ := Q.different h
  rw [card_insert_of_notMem (by simp [h,ha.symm]), card_pair hb.symm]

theorem close {B : Finset V} (hB : B ∈ Q.triples) (hx : x ∈ B) (hy : y ∈ B) :
    Q.op x y ∈ B := by
  obtain ⟨a,b,h,rfl⟩ := hB
  have h₁ : Q.op b (Q.op a b) = a := by rw [Q.comm a b, Q.inv]
  have h₂ : Q.op (Q.op a b) b = a := (Q.comm _ _).trans h₁
  have h₃ : Q.op (Q.op a b) a = b := (Q.comm _ _).trans (Q.inv a b)
  have h₄ := Q.comm b a
  simp only [mem_insert, mem_singleton] at hx hy ⊢
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact .inl (Q.idem _) | exact .inr (.inl (Q.idem _)) |
      exact .inr (.inr (Q.idem _)) | exact .inr (.inr rfl) |
      exact .inr (.inr h₄) | exact .inr (.inl (Q.inv _ _)) |
      exact .inr (.inl h₃) | exact .inl h₁ | exact .inl h₂

/-- Recover the unordered blocks from the operation. -/
noncomputable def system : SteinerTripleSystem V where
  blocks := Q.triples
  size := Q.triples_size
  pair := by
    intro x y h
    have ht : ({x,y,Q.op x y} : Finset V) ∈ Q.triples := ⟨x,y,h,rfl⟩
    refine ⟨_, ⟨ht,by simp,by simp⟩, ?_⟩
    rintro B ⟨hb,hx,hy⟩
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hx,hy,Q.close hb hx hy]
    · rw [Q.triples_size _ hb, Q.triples_size _ ht]

@[simp] theorem system_third (x y : V) : Q.system.third x y = Q.op x y := by
  by_cases h : x = y
  · subst y; rw [SteinerTripleSystem.third_self,Q.idem]
  exact (Q.system.block_iff h).mp ⟨x,y,h,rfl⟩

@[simp] theorem system_operation : Q.system.operation = Q := by
  have he : Q.system.operation.op = Q.op := funext (fun x => funext (Q.system_third x))
  have key : ∀ A B : SteinerOperation V, A.op = B.op → A = B := by
    rintro ⟨a,_,_,_⟩ ⟨b,_,_,_⟩ e
    change a = b at e
    cases e
    rfl
  exact key _ _ he

end SteinerOperation

namespace SteinerTripleSystem

variable {V : Type u} (S : SteinerTripleSystem V)

@[simp] theorem operation_system : S.operation.system = S := by
  have he : S.operation.system.blocks = S.blocks := by
    ext B
    constructor
    · rintro ⟨x,y,h,rfl⟩
      exact (S.third_spec h).2.2
    · intro hB
      obtain ⟨x,y,z,h,_,_,he⟩ := card_eq_three.mp (S.size B hB)
      exact ⟨x,y,h,S.block_eq h hB (by rw [he]; simp) (by rw [he]; simp)⟩
  have key : ∀ A B : SteinerTripleSystem V, A.blocks = B.blocks → A = B := by
    rintro ⟨a,_,_⟩ ⟨b,_,_⟩ e
    change a = b at e
    cases e
    rfl
  exact key _ _ he

noncomputable def equivOperation (V : Type u) : SteinerTripleSystem V ≃ SteinerOperation V :=
  ⟨operation, SteinerOperation.system, operation_system, SteinerOperation.system_operation⟩

end SteinerTripleSystem

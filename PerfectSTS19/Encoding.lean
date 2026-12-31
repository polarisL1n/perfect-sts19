import PerfectSTS19.Perfect
import PerfectSTS19.Transport
import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSeven.Circuit

/-!
# The carrier and table in the extracted search

This file never imports the catalogue. For every injection into the storage
type and *every* implementation on the complement we prove both directions
of the barrier equivalence. Only distinct pairs on the carrier matter.
-/

open scoped Classical
open Sts19

universe u

namespace Sts19

/-- Exactly the last field of Space, without bundling in its conclusion. -/
def BarrierOn (A : Points) (t : P → P → P) : Prop :=
  ∀ {a b}, a ∈ A → b ∈ A → a ≠ b →
    ∀ T ⊆ A \ {a,b,t a b}, (∀ q ∈ T, t a q ∈ T ∧ t b q ∈ T) →
      T.card ≠ 4 ∧ T.card ≠ 6 ∧ T.card ≠ 8

end Sts19

namespace SteinerTripleSystem

variable {V : Type u} (S : SteinerTripleSystem V) (e : V ↪ P) (A : Points) (t : P → P → P)

/-- Every stored point has a unique original name. -/
def Carrier (e : V ↪ P) (A : Points) : Prop := ∀ q, q ∈ A ↔ ∃ v, e v = q

/-- The output on distinct pairs agrees with the block system. -/
def Agrees : Prop := ∀ x y, x ≠ y → t (e x) (e y) = e (S.third x y)

variable {S e A t}

theorem barrier_transport (h19 : Nat.card V = 19) (ha : Carrier e A)
    (ht : S.Agrees e t) : S.Perfect ↔ BarrierOn A t := by
  have pairwise : ∀ x y : V, ∀ h : x ≠ y, (S.links h).Barrier ↔
      ∀ T ⊆ A \ {e x,e y,t (e x) (e y)}, (∀ q ∈ T, t (e x) q ∈ T ∧ t (e y) q ∈ T) →
        T.card ≠ 4 ∧ T.card ≠ 6 ∧ T.card ≠ 8 := by
    intro x y h
    let d : S.outside x y ↪ P := ⟨fun w => e w.val,
      fun _ _ he => Subtype.ext (e.injective he)⟩
    apply (S.links h).barrier_iff_image d
    · intro z
      rw [Finset.mem_sdiff, ha, ht x y h]
      constructor
      · rintro ⟨⟨w,rfl⟩,hw⟩
        simp only [Finset.mem_insert,Finset.mem_singleton, e.injective.eq_iff,
          not_or] at hw
        exact ⟨⟨w,S.mem_outside.mpr hw⟩,rfl⟩
      · rintro ⟨w,rfl⟩
        refine ⟨⟨w.val,rfl⟩,?_⟩
        change e w.val ∉ ({e x,e y,e (S.third x y)} : Points)
        simp only [Finset.mem_insert,Finset.mem_singleton, e.injective.eq_iff, not_or]
        exact S.mem_outside.mp w.property
    · intro w
      exact ht _ _ (S.mem_outside.mp w.property).1.symm
    · intro w
      exact ht _ _ (S.mem_outside.mp w.property).2.1.symm
  rw [S.perfect_iff_barrier h19]
  constructor
  · intro h a b ha' hb' hab
    obtain ⟨x,rfl⟩ := (ha _).mp ha'
    obtain ⟨y,rfl⟩ := (ha _).mp hb'
    have hxy : x ≠ y := fun he => hab (congrArg e he)
    exact (pairwise x y hxy).mp (h x y hxy)
  · intro h x y hxy
    exact (pairwise x y hxy).mpr
      (h ((ha _).mpr ⟨x,rfl⟩) ((ha _).mpr ⟨y,rfl⟩) (e.injective.ne hxy))

variable (S e)

/-- Fill the two unused rows and columns by any ambient table. -/
noncomputable def encodeFn (pad : P → P → P) : P → P → P :=
  Function.extend e
    (fun x => Function.extend e (fun y => e (S.third x y)) (pad (e x))) pad

@[simp] theorem encodeFn_apply (pad : P → P → P) (x y : V) :
    S.encodeFn e pad (e x) (e y) = e (S.third x y) := by
  rw [encodeFn, e.injective.extend_apply, e.injective.extend_apply]

theorem encode_agrees (pad : P → P → P) : S.Agrees e (S.encodeFn e pad) :=
  fun x y _ => S.encodeFn_apply e pad x y

/-- Store all and only the points in the range of the injection. -/
noncomputable def carrier (e : V ↪ P) : Points :=
  (Set.range e).toFinite.toFinset

theorem carrier_spec : Carrier e (carrier e) := by
  intro z
  simp only [carrier, Set.Finite.mem_toFinset, Set.mem_range]

theorem carrier_card : (carrier e).card = Nat.card V := by
  rw [← Set.ncard_coe_finset]
  have hr : (carrier e : Set P) = e '' Set.univ := by
    ext z
    rw [Finset.mem_coe, carrier_spec e]
    simp
  rw [hr,Set.ncard_image_of_injective _ e.injective,Set.ncard_univ]

/-- Bundle a perfect design on an arbitrary type as a Space. -/
noncomputable def encode (pad : P → P → P) (h19 : Nat.card V = 19) (hp : S.Perfect) :
    Space where
  V := carrier e
  size := (carrier_card e).trans h19
  f := S.encodeFn e pad
  comm := by
    intro a b ha hb _
    obtain ⟨x,rfl⟩ := (carrier_spec e _).mp ha
    obtain ⟨y,rfl⟩ := (carrier_spec e _).mp hb
    rw [S.encodeFn_apply,S.encodeFn_apply,S.third_comm x y]
  pair := by
    intro a b ha hb hab
    obtain ⟨x,rfl⟩ := (carrier_spec e _).mp ha
    obtain ⟨y,rfl⟩ := (carrier_spec e _).mp hb
    have hxy : x ≠ y := fun he => hab (congrArg e he)
    obtain ⟨h₁,h₂,_⟩ := S.third_spec hxy
    rw [S.encodeFn_apply,S.encodeFn_apply,S.third_inv]
    exact ⟨(carrier_spec e _).mpr ⟨_,rfl⟩, e.injective.ne h₁,e.injective.ne h₂,rfl⟩
  barrier := (barrier_transport h19 (carrier_spec e) (S.encode_agrees e pad)).mp hp

/-- The embedding always exists at order 19. -/
noncomputable def storage (h19 : Nat.card V = 19) : V ↪ P := by
  have := Nat.finite_of_card_ne_zero (show Nat.card V ≠ 0 by omega)
  let := Fintype.ofFinite V
  exact (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans h19)).toEmbedding.trans
    (Fin.castLEEmb (show 19 ≤ 21 by decide))

end SteinerTripleSystem

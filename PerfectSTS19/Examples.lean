import PerfectSTS19.Perfect
import PerfectSTS19.Transport

/-!
# Non-vacuity and regression tests

These results use neither a stored table nor a refutation. The example of
order 19 also has a pair with a full cycle, so testing one pair would be
insufficient.
-/

open scoped Classical

namespace SteinerTripleSystem

/-- Any two disjoint matchings on four or six points already form one cycle. -/
theorem perfect_small {V : Type*} (S : SteinerTripleSystem V)
    (hs : Nat.card V = 7 ∨ Nat.card V = 9) : S.Perfect := by
  have := Nat.finite_of_card_ne_zero (show Nat.card V ≠ 0 by omega)
  apply S.perfect_iff_connected.mpr
  intro x y h
  have hc := S.outside_card h
  have : Nonempty ↥(S.outside x y) :=
    (Nat.card_pos_iff.mp (show 0 < Nat.card (S.outside x y) by omega)).1
  apply (S.links h).connected_iff_noSmallClosed.mpr
  intro U hu hn
  have hl := (S.links h).closed_large hu hn
  omega

/-- The original point names may be used for the closure test. -/
theorem pair_barrier {V : Type*} [Fintype V] [DecidableEq V] (S : SteinerTripleSystem V)
    {x y : V} (h : x ≠ y) :
    (S.links h).Barrier ↔ ∀ T ⊆ (Finset.univ \ {x,y,S.third x y}),
      (∀ q ∈ T, S.third x q ∈ T ∧ S.third y q ∈ T) →
      T.card ≠ 4 ∧ T.card ≠ 6 ∧ T.card ≠ 8 := by
  apply (S.links h).barrier_iff_image (⟨Subtype.val,Subtype.val_injective⟩ : S.outside x y ↪ V)
  · intro z
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton,not_or]
    exact ⟨fun hz => ⟨⟨z,S.mem_outside.mpr hz⟩,rfl⟩,
      by rintro ⟨v,rfl⟩; exact S.mem_outside.mp v.property⟩
  · intro w; rfl
  · intro w; rfl

end SteinerTripleSystem

namespace Examples

/-- Binary vector addition on the nonzero three-bit words, with idempotent diagonal. -/
def xor7 (a b : Fin 7) : Fin 7 :=
  if a = b then a else
    ⟨(((a.val+1) ^^^ (b.val+1)) - 1) % 7,Nat.mod_lt _ (by decide)⟩

def fano : SteinerOperation (Fin 7) where
  op := xor7
  idem := by decide +kernel
  comm := by decide +kernel
  inv := by decide +kernel

theorem fano_perfect : fano.system.Perfect :=
  fano.system.perfect_small (.inl (by simp))

/-- Difference table for the translates of 014, 029 and {0,5,11} modulo 19. -/
def offset : Nat → Nat
  | 1 => 4 | 2 => 9 | 3 => 18 | 4 => 1 | 5 => 11 | 6 => 14
  | 7 => 17 | 8 => 13 | 9 => 2 | 10 => 12 | 11 => 5 | 12 => 10
  | 13 => 8 | 14 => 6 | 15 => 16 | 16 => 15 | 17 => 7 | 18 => 3
  | _ => 0

def cyclicOp (a b : Fin 19) : Fin 19 :=
  ⟨(a.val + offset ((b.val + 19 - a.val) % 19)) % 19,Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 2000000 in
def cyclic : SteinerOperation (Fin 19) where
  op := cyclicOp
  idem := by decide +kernel
  comm := by decide +kernel
  inv := by decide +kernel

theorem order19_inhabited : Nonempty (SteinerTripleSystem (Fin 19)) :=
  ⟨cyclic.system⟩

/-- A concrete short cycle 7,17,16,15 for the pair 0,1. -/
theorem cyclic_not_perfect : ¬ cyclic.system.Perfect := by
  intro hp
  have hb := (cyclic.system.perfect_iff_barrier (by simp)).mp hp 0 1 (by decide)
  have h := (cyclic.system.pair_barrier (by decide : (0 : Fin 19) ≠ 1)).mp hb
    {7,17,16,15}
  simp only [SteinerOperation.system_third] at h
  exact (h (by decide +kernel) (by decide +kernel)).1 (by decide +kernel)

/-- The other pair 0,3 does have a full cycle, witnessed by an explicit traversal. -/
def tour : Fin 16 → Fin 19 :=
  fun i => match i.val with
  | 0 => 1 | 1 => 4 | 2 => 7 | 3 => 17 | 4 => 9 | 5 => 2 | 6 => 6 | 7 => 14
  | 8 => 8 | 9 => 13 | 10 => 15 | 11 => 16 | 12 => 11 | 13 => 5 | 14 => 12 | _ => 10

theorem tour_spec :
    (∀ i j, tour i = tour j → i = j) ∧
    (∀ i, tour i ≠ 0 ∧ tour i ≠ 3 ∧ tour i ≠ cyclic.op 0 3) ∧
    (∀ i, cyclic.op (if i.val % 2 = 0 then 0 else 3) (tour i) = tour (i+1)) := by
  decide +kernel

end Examples

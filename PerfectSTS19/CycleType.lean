import PerfectSTS19.Perfect
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The ordinary multiset of cycle lengths

This module needs no representation by tables and no exclusion result.
It classifies the possible partitions at order 19, without asserting that
each partition is realized by a particular system.
-/

open Finset SimpleGraph
open scoped Classical

universe u

namespace SteinerTripleSystem

variable {V : Type u} [Finite V] (S : SteinerTripleSystem V) {x y : V}

theorem cycleType_card (h : x ≠ y) :
    (S.cycleType h).card = Nat.card (S.cycleGraph h).ConnectedComponent := by
  let := Fintype.ofFinite (S.cycleGraph h).ConnectedComponent
  unfold cycleType
  rw [Multiset.card_map, Finset.card_val, card_univ, Nat.card_eq_fintype_card]

theorem cycleType_sum (h : x ≠ y) :
    (S.cycleType h).sum = Nat.card V - 3 := by
  let G := S.cycleGraph h
  let := Fintype.ofFinite G.ConnectedComponent
  let := Fintype.ofFinite (S.outside x y)
  have hf (c : G.ConnectedComponent) :
      c.supp.ncard = ∑ a ∈ univ.filter (fun a => G.connectedComponentMk a = c), (1:ℕ) := by
    have he : c.supp =
        (↑(univ.filter (fun a => G.connectedComponentMk a = c)) : Set (S.outside x y)) := by
      ext a
      simp [ConnectedComponent.mem_supp_iff]
    rw [he, Set.ncard_coe_finset]
    simp
  change (∑ c : G.ConnectedComponent, c.supp.ncard) = Nat.card V - 3
  conv_lhs => arg 2; ext c; rw [hf c]
  refine (sum_fiberwise univ G.connectedComponentMk (fun _ => (1:ℕ))).trans ?_
  rw [← S.outside_card h, Nat.card_eq_fintype_card]
  simp

theorem cycleType_lengths (h : x ≠ y) {n : ℕ} (hn : n ∈ S.cycleType h) :
    4 ≤ n ∧ Even n := by
  unfold cycleType at hn
  obtain ⟨c,_,rfl⟩ := Multiset.mem_map.mp hn
  obtain ⟨_,_,_,_,e,even,bound⟩ := (S.links h).component_cycle c
  exact e ▸ And.intro bound even

theorem cycleType_single_iff (h : x ≠ y) :
    S.cycleType h = {Nat.card V - 3} ↔ (S.cycleGraph h).Connected := by
  rw [← card_connectedComponent_eq_one_iff, ← S.cycleType_card h]
  constructor
  · intro he
    rw [he, Multiset.card_singleton]
  · intro ho
    obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp ho
    have hs := S.cycleType_sum h
    rw [ha, Multiset.sum_singleton] at hs
    rw [ha,hs]

theorem perfect_iff_cycleType_16 (h19 : Nat.card V = 19) :
    S.Perfect ↔ ∀ x y : V, ∀ h : x ≠ y, S.cycleType h = {16} := by
  rw [S.perfect_iff_connected]
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun h => ?_
  simpa only [h19] using (S.cycleType_single_iff h).symm

def Partition16 (l : List ℕ) : Prop :=
  l = [4,4,4,4] ∨ l = [4,4,8] ∨ l = [4,6,6] ∨ l = [4,12] ∨
  l = [6,10] ∨ l = [8,8] ∨ l = [16]

private theorem classify (l : List ℕ) (sorted : l.Pairwise (· ≤ ·))
    (sum : l.sum = 16) (bounds : ∀ n ∈ l, 4 ≤ n ∧ n % 2 = 0) :
    Partition16 l := by
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,t⟩⟩⟩⟩⟩ <;>
    simp [Partition16, List.pairwise_cons] at sorted sum bounds ⊢ <;> omega

theorem cycleType_options (h19 : Nat.card V = 19) (h : x ≠ y) :
    ∃ l : List ℕ, (l : Multiset ℕ) = S.cycleType h ∧ Partition16 l := by
  have rep (m : Multiset ℕ) : ∃ r : List ℕ, (r : Multiset ℕ) = m := by
    induction m using Quotient.inductionOn with
    | _ r => exact ⟨r,rfl⟩
  obtain ⟨r,hr⟩ := rep (S.cycleType h)
  let l := r.mergeSort (fun a b => decide (a ≤ b))
  have hl : (l : Multiset ℕ) = S.cycleType h :=
    (Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)).trans hr
  refine ⟨l,hl,classify l (List.pairwise_mergeSort' (· ≤ ·) r) ?_ ?_⟩
  · rw [← Multiset.sum_coe,hl,S.cycleType_sum h,h19]
  · intro n hn
    obtain ⟨lo,ev⟩ := S.cycleType_lengths h
      (show n ∈ S.cycleType h by rw [← hl,Multiset.mem_coe]; exact hn)
    exact ⟨lo,Nat.even_iff.mp ev⟩

end SteinerTripleSystem

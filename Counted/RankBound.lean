import Counted.HistogramFacts

/-!
# A sufficient condition for optimality of a prefix

Partition the sites into rows by their first allowed label. An omitted row
loses at least p sites unless a newly selected label outside its protected
set recovers some of them. Bound these recoveries and new sites jointly
by q per new label. Everything in this file applies to arbitrary finite
incidence systems with ordered labels.
-/

namespace Counted.Ranked
open Finset

universe u v
variable {W : Type u} [Fintype W] [LinearOrder W] {R : Type v} [DecidableEq R]

variable (A : W → Finset R)

def earlier (i : W) : Finset W := univ.filter (· < i)

def row (i : W) : Finset R := A i \ (earlier i).biUnion A

def single (i : W) : Finset R := A i \ (univ.erase i).biUnion A

def cell (i j : W) : ℕ := (row A i ∩ A j).card

def score (U : Finset W) : ℕ := (U.biUnion A).card

def part (U : Finset W) (i : W) : ℕ := (row A i ∩ U.biUnion A).card

theorem row_mem (i : W) (r : R) :
    r ∈ row A i ↔ r ∈ A i ∧ ∀ j : W, j < i → r ∉ A j := by
  simp [row,earlier]

theorem diag (i : W) : cell A i i = (row A i).card := by
  unfold cell
  rw [inter_eq_left.mpr (fun r h => ((row_mem A i r).mp h).1)]

theorem score_sum (U : Finset W) : score A U = ∑ i, part A U i := by
  let f := fun i => row A i ∩ U.biUnion A
  have he : U.biUnion A = univ.biUnion f := by
    ext r
    constructor
    · intro h
      have ne : (univ.filter (fun i => r ∈ A i)).Nonempty := by
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
        exact ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      let m := (univ.filter (fun i => r ∈ A i)).min' ne
      refine mem_biUnion.mpr ⟨m,mem_univ _,mem_inter.mpr ⟨(row_mem A _ _).mpr ⟨?_,?_⟩,h⟩⟩
      · exact (mem_filter.mp (min'_mem _ ne)).2
      · exact fun j hj hr => hj.not_ge (min'_le _ j (mem_filter.mpr ⟨mem_univ _,hr⟩))
    · intro h
      obtain ⟨_,_,hr⟩ := mem_biUnion.mp h
      exact (mem_inter.mp hr).2
  unfold score
  rw [he,card_biUnion]
  · rfl
  intro i _ j _ h
  apply disjoint_left.mpr
  intro r hr hs
  have x := (row_mem A i r).mp (mem_inter.mp hr).1
  have y := (row_mem A j r).mp (mem_inter.mp hs).1
  rcases lt_or_gt_of_ne h with a|a
  · exact y.2 _ a x.1
  · exact x.2 _ a y.1

theorem part_le (U : Finset W) (i : W) : part A U i ≤ cell A i i := by
  rw [diag]
  exact card_le_card inter_subset_left

theorem full (P : Finset W) (i : W) (hi : i ∈ P) : part A P i = cell A i i := by
  rw [part,diag,inter_eq_left.mpr]
  intro r hr
  exact mem_biUnion.mpr ⟨i,hi,((row_mem A i _).mp hr).1⟩

theorem part_union (U V E : Finset W) (i : W) (h : U ⊆ V ∪ E) :
    part A U i ≤ part A V i + ∑ j ∈ E, cell A i j := by
  have ht : row A i ∩ U.biUnion A ⊆
      (row A i ∩ V.biUnion A) ∪ (row A i ∩ E.biUnion A) := by
    intro r hr
    obtain ⟨x,y⟩ := mem_inter.mp hr
    obtain ⟨j,hj,z⟩ := mem_biUnion.mp y
    rcases Finset.mem_union.mp (h hj) with v|e
    · exact Finset.mem_union.mpr (Or.inl (mem_inter.mpr ⟨x,mem_biUnion.mpr ⟨j,v,z⟩⟩))
    · exact Finset.mem_union.mpr (Or.inr (mem_inter.mpr ⟨x,mem_biUnion.mpr ⟨j,e,z⟩⟩))
  refine (card_le_card ht).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  rw [inter_biUnion]
  exact card_biUnion_le

theorem exclusive (U : Finset W) (i : W) (h : i ∉ U) :
    part A U i + (single A i).card ≤ cell A i i := by
  have hs : single A i ⊆ row A i \ U.biUnion A := by
    intro r hr
    obtain ⟨x,y⟩ := mem_sdiff.mp hr
    refine mem_sdiff.mpr ⟨(row_mem A i r).mpr ⟨x,?_⟩,?_⟩
    · intro j hj hjr
      exact y (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨hj.ne,mem_univ _⟩,hjr⟩)
    · intro hz
      obtain ⟨j,hj,z⟩ := mem_biUnion.mp hz
      have ne : j ≠ i := fun e => h (e ▸ hj)
      exact y (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne,mem_univ _⟩,z⟩)
  rw [diag,Nat.add_comm]
  exact (Nat.add_le_add_right (card_le_card hs) _).trans
    (card_sdiff_add_card_inter (row A i) (U.biUnion A)).le

def debit (P : Finset W) (D : W → Finset W) (i j : W) : ℕ :=
  if i ∈ P ∧ j ∈ D i then 0 else cell A i j

/-- Every retained row has a private lower bound p. A newly purchased
column can contribute at most q to all other uncovered portions together. -/
structure Certificate (P : Finset W) (D : W → Finset W) (p q : ℕ) : Prop where
  protect : ∀ i ∈ P, P ⊆ D i
  lower : ∀ i ∈ P, p ≤ (single A i).card ∨
    p + ∑ j ∈ (D i).erase i, cell A i j ≤ cell A i i
  upper : ∀ j ∉ P, (∑ i, debit A P D i j) ≤ q

variable {A} {P : Finset W} {D : W → Finset W} {p q : ℕ}

theorem Certificate.local_bound (h : Certificate A P D p q) (U : Finset W) (i : W) (a : ℕ)
    (floor : i ∈ P → a ≤ (single A i).card ∨
      a + ∑ j ∈ (D i).erase i, cell A i j ≤ cell A i i) :
    part A U i + (if i ∈ P \ U then a else 0) ≤
      part A P i + ∑ j ∈ U \ P, debit A P D i j := by
  by_cases hi : i ∈ P
  · rw [full A P _ hi]
    by_cases hu : i ∈ U
    · simp only [mem_sdiff,hu,not_true_eq_false,and_false,ite_false,add_zero]
      exact (part_le A U i).trans (Nat.le_add_right _ _)
    rw [ite_eq_left (mem_sdiff.mpr ⟨hi,hu⟩)]
    rcases floor hi with h₁|h₂
    · exact (Nat.add_le_add_left h₁ _).trans
        ((exclusive A U i hu).trans (Nat.le_add_right _ _))
    · have sub : U ⊆ (D i).erase i ∪ ((U \ P).filter (· ∉ D i)) := by
        intro j hj
        by_cases hd : j ∈ D i
        · exact Finset.mem_union.mpr (Or.inl (mem_erase.mpr ⟨fun e => hu (e ▸ hj),hd⟩))
        · exact Finset.mem_union.mpr (Or.inr (mem_filter.mpr
            ⟨mem_sdiff.mpr ⟨hj,fun hjp => hd (h.protect i hi hjp)⟩,hd⟩))
      have hp := part_union A _ _ _ i sub
      have hb : part A ((D i).erase i) i ≤ ∑ j ∈ (D i).erase i, cell A i j := by
        rw [part,inter_biUnion]
        exact card_biUnion_le
      rw [sum_filter] at hp
      simp only [debit,hi,true_and]
      simp only [ite_not] at hp
      omega
  · simp only [debit,hi,false_and,ite_false,mem_sdiff,add_zero]
    apply part_union
    intro j hj
    by_cases h' : j ∈ P
    · exact Finset.mem_union.mpr (Or.inl h')
    · exact Finset.mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hj,h'⟩))

theorem Certificate.weighted (h : Certificate A P D p q) (U : Finset W) (a b : W → ℕ)
    (lower : ∀ i ∈ P, a i ≤ (single A i).card ∨
      a i + ∑ j ∈ (D i).erase i, cell A i j ≤ cell A i i)
    (upper : ∀ j ∉ P, (∑ i, debit A P D i j) ≤ b j) :
    score A U + ∑ i ∈ P \ U, a i ≤ score A P + ∑ j ∈ U \ P, b j := by
  have e (V : Finset W) : (∑ i, if i ∈ V then a i else 0) = ∑ i ∈ V, a i := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  have t := sum_le_sum (s := univ) (fun i _ => h.local_bound U i (a i) (lower i))
  rw [sum_add_distrib,sum_add_distrib,e,← score_sum,← score_sum,sum_comm] at t
  have up := sum_le_sum (s := U \ P) (fun j hj => upper j (mem_sdiff.mp hj).2)
  exact t.trans (Nat.add_le_add_left up _)

theorem Certificate.bound (h : Certificate A P D p q) (U : Finset W) :
    score A U + (P \ U).card*p ≤ score A P + (U \ P).card*q := by
  have b := h.weighted U (fun _ => p) (fun _ => q) h.lower h.upper
  rw [sum_const_nat (m := p) (fun _ _ => rfl),
      sum_const_nat (m := q) (fun _ _ => rfl)] at b
  exact b

theorem Certificate.optimal (h : Certificate A P D p q) (hg : q ≤ p)
    (U : Finset W) (size : U.card = P.card) : score A U ≤ score A P := by
  have e := h.bound U
  rw [card_sdiff_comm size] at e
  have h' := Nat.mul_le_mul_left (P \ U).card hg
  omega

end Counted.Ranked

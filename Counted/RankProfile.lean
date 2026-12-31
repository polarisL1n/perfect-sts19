import Counted.RankMass
import PerfectSTS19.Coverage

/-!
# Universality over all length profiles

The forward implication sums level inequalities. Conversely, for any
two k-subsets, charge six bits on the set and seven off the set.
The same argument applies to arbitrary instances on this alphabet.
-/

namespace Counted.Ranked
open Finset Pricing Pricing.Code Pricing.Coverage

def Universal (xs : List Site) (o : Label ≃ Label) (f : Occ xs → Label) : Prop :=
  Legal xs f ∧ ∀ (p q : Label → Nat),
    Monotone (p ∘ o) → (∀ n, (level q n).card = (level p n).card) →
    ∀ g, Legal xs g → (∑ r, p (f r)) ≤ ∑ r, q (g r)

theorem ordered_level (o : Label ≃ Label) (p : Label → Nat) (mon : Monotone (p ∘ o)) (n : Nat) :
    level p n = (initial (level p n).card).image o := by
  apply eq_of_subset_of_card_le
  · intro w hw
    let i := o.symm w
    have sub : (initial (i.val+1)).image o ⊆ level p n := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      have a : j ≤ i := Nat.le_of_lt_succ ((initial_mem _ _).mp hj)
      have comp : p (o j) ≤ p (o i) := mon a
      rw [show o i = w from o.apply_symm_apply _] at comp
      exact mem_filter.mpr ⟨mem_univ _,comp.trans (mem_filter.mp hw).2⟩
    have b := card_le_card sub
    rw [step,min_eq_left i.isLt] at b
    exact mem_image.mpr ⟨i,(initial_mem _ _).mpr b,o.apply_symm_apply _⟩
  · rw [step]
    exact min_le_left _ _

variable {xs : List Site} {o : Label ≃ Label} {f : Occ xs → Label}

theorem all_profiles (h : Dominant xs o f) : Universal xs o f := by
  refine ⟨h.1,?_⟩
  intro p q mon same g hg
  apply of_count (p := fun r => p (f r)) (q := fun r => q (g r))
  intro n
  have b := h.2 g hg (level q n)
  rw [same n,← ordered_level o p mon n] at b
  rw [count_eq,count_eq]
  simpa only [mass,chosen,level,mem_filter,mem_univ,true_and] using b

def twoLengths (V : Finset Label) (w : Label) := if w ∈ V then 6 else 7

theorem two_cost (xs : List Site) (f : Occ xs → Label) (V : Finset Label) :
    (∑ r, twoLengths V (f r)) + mass xs f V = xs.length * 7 := by
  rw [mass,chosen,card_filter,← sum_add_distrib,
    sum_const_nat (m := 7) (by intro r _; unfold twoLengths; split <;> decide),card_univ]
  rw [Fintype.card_fin]

theorem same_profile (U V : Finset Label) (h : U.card = V.card) (n : Nat) :
    (level (twoLengths U) n).card = (level (twoLengths V) n).card := by
  have e (B : Finset Label) : level (twoLengths B) n =
      if n < 6 then ∅ else if n = 6 then B else univ := by
    ext i
    rw [level,mem_filter,and_iff_right (mem_univ _),twoLengths]
    by_cases lo : n < 6
    · rw [ite_eq_left lo]
      simp only [notMem_empty,iff_false]
      split <;> omega
    rw [ite_eq_right lo]
    by_cases e : n = 6
    · rw [ite_eq_left e]
      split <;> simp_all
    rw [ite_eq_right e]
    simp only [mem_univ,iff_true]
    split <;> omega
  rw [e,e]
  split <;> first | rfl | split <;> first | rfl | exact h

theorem two_ordered (o : Label ≃ Label) (k : Nat) :
    Monotone (twoLengths ((initial k).image o) ∘ o) := by
  intro i j le
  have ins (v : Label) : o v ∈ (initial k).image o ↔ v.val < k := by
    simp [mem_image,initial_mem,o.injective.eq_iff]
  have lt : i.val ≤ j.val := le
  simp only [Function.comp_apply,twoLengths,ins]
  split <;> split <;> omega

theorem profile_iff : Universal xs o f ↔ Dominant xs o f := by
  refine ⟨?_,all_profiles⟩
  intro h
  refine ⟨h.1,?_⟩
  intro g hg U
  have sz : U.card ≤ 57 := (card_le_univ _).trans (Fintype.card_fin _).le
  let V := (initial U.card).image o
  have eq : U.card = V.card := by unfold V; rw [step,min_eq_left sz]
  have comp := h.2 (twoLengths V) (twoLengths U) (two_ordered _ _) (same_profile U V eq) g hg
  have l := two_cost xs f V
  have r := two_cost xs g U
  change mass xs g U ≤ mass xs f V
  omega

theorem unique_profile (all : Levels xs) (te : Tie xs)
    (nonempty : ∀ r, ∃ w, r ∈ incidence xs w) :
    ∃ f : Occ xs → Label, FirstChoice xs f ∧
      ∀ (order : Label ≃ Label) (g : Occ xs → Label),
        Universal xs order g ↔ order = perm ∧ g = f := by
  obtain ⟨f,hf,t⟩ := unique_majorant all te nonempty
  exact ⟨f,hf,fun order g => profile_iff.trans (t order g)⟩

end Counted.Ranked

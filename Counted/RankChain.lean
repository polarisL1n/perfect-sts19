import Counted.RankTie

/-!
# A unique nested chain of maximum covers

The competing optimum at size fourteen contains label 45. The unique
size-fifteen optimum omits it. Consequently the tie leaves the nested
chain unique.
-/

namespace Counted.Ranked
open Finset Pricing.Code

def rival := alt.image perm

def Levels (xs : List Site) : Prop :=
  ∀ U : Finset Label,
    U = leading U.card ∨ U = rival ∨
      score (incidence xs) U < score (incidence xs) (leading U.card)

def Tie (xs : List Site) : Prop :=
  rival.card = 14 ∧ rival ≠ leading 14 ∧
  score (incidence xs) (leading 14) = 1516654 ∧ score (incidence xs) rival = 1516654

theorem different : rival.card = 14 ∧ rival ≠ leading 14 ∧
    45 ∈ rival ∧ 45 ∉ leading 15 ∧ (leading 14).erase 38 ∪ {45} = rival := by
  decide +kernel

theorem ranked_tie (xs : List Site) (len : xs.length < 4194304) (hz : matrix xs = measured) :
    Tie xs := by
  have t := tie_exact len hz
  rw [rank_score,rank_score] at t
  exact ⟨different.1,different.2.1,t⟩

theorem levels (xs : List Site) (len : xs.length < 4194304)
    (t : Totals (tally xs)) (sm : Small.hist xs = Small.z64) (hz : matrix xs = measured) :
    Levels xs := by
  intro U
  by_cases few : U.card < 5
  · exact (early xs len t sm U few).imp_right Or.inr
  have limit : U.card ≤ 57 := (card_le_univ _).trans (Fintype.card_fin _).le
  by_cases full : U.card = 57
  · left
    rw [full]
    have a : U = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ,Fintype.card_fin,full])
    have b : leading 57 = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ,Fintype.card_fin,leading_card _ le_rfl])
    exact a.trans b.symm
  have hi : U.card < 57 := lt_of_le_of_ne limit full
  let V := U.image perm.symm
  have vc : V.card = U.card := card_image_of_injective _ perm.symm.injective
  have back : V.image perm = U := by simp [V,image_image]
  by_cases cmp : score (incidence xs) U < score (incidence xs) (leading U.card)
  · exact Or.inr (Or.inr cmp)
  have ge : score (byRank xs) (initial U.card) ≤ score (byRank xs) V := by
    rw [rank_score,rank_score,back]
    exact le_of_not_gt cmp
  by_cases four : U.card = 14
  · rw [four] at ge vc ⊢
    rcases only_tie len hz V vc ge with a|b
    · exact Or.inl (back.symm.trans (congrArg (Finset.image perm) a))
    · exact Or.inr (Or.inl (back.symm.trans (congrArg (Finset.image perm) b)))
  have r := middle_unique len hz U.card (Nat.le_of_not_lt few) hi four V vc ge
  exact Or.inl (back.symm.trans (congrArg (Finset.image perm) r))

theorem dominates {xs : List Site} (all : Levels xs) (tie : Tie xs)
    (U : Finset Label) : score (incidence xs) U ≤ score (incidence xs) (leading U.card) := by
  rcases all U with e|rfl|lt
  · exact (congrArg (score (incidence xs)) e).le
  · rw [tie.1,tie.2.2.1,tie.2.2.2]
  · exact lt.le

def Nested (xs : List Site) (order : Label ≃ Label) : Prop :=
  ∀ U : Finset Label, score (incidence xs) U ≤
    score (incidence xs) ((initial U.card).image order)

theorem step (k : Nat) (order : Label ≃ Label) :
    ((initial k).image order).card = min k 57 := by
  rw [card_image_of_injective _ order.injective]
  by_cases h : k ≤ 57
  · exact (initial_card k h).trans (min_eq_left h).symm
  have e : initial k = univ := by
    ext i
    simp only [initial_mem,mem_univ,iff_true]
    omega
  rw [e,card_univ,Fintype.card_fin,min_eq_right (by omega)]

theorem nested_unique {xs : List Site} (all : Levels xs) (tie : Tie xs)
    (order : Label ≃ Label) : Nested xs order ↔ order = perm := by
  refine ⟨?_,fun e => e.symm ▸ dominates all tie⟩
  intro optimal
  have pick (k : Nat) (hk : k ≤ 57) :
      (initial k).image order = leading k ∨ (k = 14 ∧ (initial k).image order = rival) := by
    have a := all ((initial k).image order)
    rw [step,min_eq_left hk] at a
    rcases a with m|b|c
    · exact Or.inl m
    · have f := congrArg card b
      rw [step,min_eq_left hk,tie.1] at f
      exact Or.inr ⟨f,b⟩
    · have w := optimal (leading k)
      rw [leading_card k hk] at w
      exact False.elim (c.not_ge w)
  have next : (initial 15).image order = leading 15 := by
    rcases pick 15 (by decide) with a|⟨b,_⟩
    · exact a
    · omega
  have eq (k : Nat) (hk : k ≤ 57) : (initial k).image order = leading k := by
    rcases pick k hk with a|⟨rfl,b⟩
    · exact a
    have sub : initial 14 ⊆ initial 15 := by decide +kernel
    have s := image_mono (f := order) sub
    rw [b,next] at s
    exact False.elim (different.2.2.2.1 (s different.2.2.1))
  apply Equiv.ext
  intro i
  have hu : order i ∈ (initial (i.val+1)).image order :=
    mem_image.mpr ⟨i,(initial_mem _ _).mpr (by omega),rfl⟩
  have hn : order i ∉ (initial i.val).image order := by
    intro a
    obtain ⟨j,hj,e⟩ := mem_image.mp a
    have f := order.injective e
    subst j
    exact Nat.lt_irrefl _ ((initial_mem _ _).mp hj)
  rw [eq _ (by omega)] at hu
  rw [eq _ (by omega)] at hn
  obtain ⟨j,hj,e⟩ := mem_image.mp hu
  have j1 := (initial_mem _ _).mp hj
  have j2 : ¬j.val < i.val :=
    fun a => hn (mem_image.mpr ⟨j,(initial_mem _ _).mpr a,e⟩)
  have : j = i := Fin.ext (by omega)
  subst j
  exact e.symm

end Counted.Ranked

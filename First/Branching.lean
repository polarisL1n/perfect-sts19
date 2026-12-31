import First.Double

/-!
# Bounds on every first branching domain

For each uncovered exterior pair, count all third points which preserve
the absence of short two-link cycles at this step.
-/

universe u

namespace Seed.Triple

variable {X : Type u} {S : Triple X} {x y z : X}

theorem domain_iff (h : S.Apart x y) :
    z ∈ S.domain x y ↔ ({x,y,z} : Set X) ∈ S.allowed := by
  constructor
  · rintro ⟨⟨a,b⟩,e⟩
    exact ⟨Set.ncard_eq_three.mpr ⟨x,y,z,h.1,a.1,b.1,rfl⟩,free_of_apart h a b,e⟩
  · rintro ⟨c,f,e⟩
    have a : x ≠ z := by
      rintro rfl
      have q : ({x,y,x} : Set X) = {y,x} := by ext; simp [or_comm]
      rw [q,Set.ncard_pair h.1.symm] at c
      contradiction
    have b : y ≠ z := by
      rintro rfl
      have q : ({x,y,y} : Set X) = {x,y} := by ext; simp
      rw [q,Set.ncard_pair h.1] at c
      contradiction
    exact ⟨⟨Apart.of_free f (by simp) (by simp) a,Apart.of_free f (by simp) (by simp) b⟩,e⟩

/-- The three possible common-neighbour counts and their sharp bounds. -/
theorem domain_cases (hm : 8 ≤ Nat.card X) (seed : S.NoShort) (h : S.Apart x y) :
    let m := Nat.card X
    let n := (S.domain x y).ncard
    let t := (S.shared x y).ncard
    (t = 0 ∧ m-11 ≤ n ∧ n ≤ m-8) ∨
    (t = 1 ∧ m-11 ≤ n ∧ n ≤ m-7) ∨
    (t = 2 ∧ m-10 ≤ n ∧ n ≤ m-8) := by
  have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by omega)
  obtain ⟨hh,_,ht⟩ := (S.noShort_iff hm).mp seed
  have t := shared_le_two ht h.1
  have cap := available_count hm h
  have ds : S.domain x y ⊆ S.available x y := fun _ hp => hp.1
  have lost := Set.ncard_sdiff_add_ncard_of_subset ds
  rw [failed_equals hm seed h] at lost
  have end₁ := end_bound h
  have end₂ := end_bound h.symm
  rw [S.shared_symm y x] at end₂
  have both := Set.ncard_union_le (S.atEnd x y) (S.atEnd y x)
  have new := new_bound hm hh h
  have all := Set.ncard_union_le (S.atEnd x y ∪ S.atEnd y x) (S.atNew x y)
  dsimp only
  by_cases zero : (S.shared x y).ncard = 0
  · have col := Set.ncard_le_ncard (Set.subset_univ (S.newColours x y))
    rw [Set.ncard_univ,show Nat.card Colour = 3 by simp [Colour]] at col
    left
    omega
  right
  by_cases one : (S.shared x y).ncard = 1
  · have smaller := few_colours hm hh h ((Set.ncard_pos (Set.toFinite (S.shared x y))).mp (by omega))
    left
    omega
  have two : (S.shared x y).ncard = 2 := by omega
  obtain ⟨sub,bound⟩ := double_info hm seed h two
  rw [Set.union_eq_self_of_subset_right sub] at lost
  right
  omega

theorem domain_bounds (hm : 8 ≤ Nat.card X) (seed : S.NoShort) (h : S.Apart x y) :
    Nat.card X-11 ≤ (S.domain x y).ncard ∧ (S.domain x y).ncard ≤ Nat.card X-7 := by
  have := domain_cases hm seed h
  dsimp only at this
  omega

theorem exists_third (hm : 12 ≤ Nat.card X) (seed : S.NoShort) (h : S.Apart x y) :
    ∃ z, ({x,y,z} : Set X) ∈ S.allowed := by
  have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by omega)
  have low := (domain_bounds (by omega) seed h).1
  obtain ⟨z,hz⟩ := (Set.ncard_pos (Set.toFinite (S.domain x y))).mp (by omega)
  exact ⟨z,(domain_iff h).mp hz⟩

theorem domain_16 (hm : Nat.card X = 16) (seed : S.NoShort) (h : S.Apart x y) :
    5 ≤ (S.domain x y).ncard ∧ (S.domain x y).ncard ≤ 9 := by
  have e := domain_bounds (by omega) seed h
  rw [hm] at e
  exact e

end Seed.Triple

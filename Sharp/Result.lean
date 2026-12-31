import Sharp.Rows

/-!
# The exact attainable first-domain sizes

All results here concern individual local extensions of partial systems.
They imply no existence of complete triple systems.
-/

namespace Seed.Triple

open Demo

theorem joint_even (m : ℕ) (hm : 20 ≤ m) (he : Even m) : joint m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have ev := Nat.even_iff.mp he
    by_cases big : 28 ≤ m
    · have prev := ih (m-8) (by omega) (by omega) (Nat.even_iff.mpr (by omega))
      have lift := Star.grow_joint (n := 10) (by omega) (by decide) prev
        (Fin 10) row00 0 (by simp) row00_ok
      rwa [show m-8+10-2 = m by omega] at lift
    have cases : m = 20 ∨ m = 22 ∨ m = 24 ∨ m = 26 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact all_20
    · exact all_22
    · exact all_24
    · exact all_26

/-- Every even exterior size starting at eighteen admits a single seed
on which all twelve patterns occur. -/
theorem full_even (m : ℕ) (hm : 18 ≤ m) (he : Even m) : full m := by
  by_cases h : m = 18
  · exact h.symm ▸ all_18
  have := Nat.even_iff.mp he
  exact joint_full (joint_even m (by omega) he)

theorem attainable (m : ℕ) (hm : 12 ≤ m) (he : Even m) {s d : ℕ} (r : rangeSD s d) :
    realizes m s d := by
  by_cases h : 18 ≤ m
  · exact full_each (full_even m h he) r
  have := Nat.even_iff.mp he
  have cases : m = 12 ∨ m = 14 ∨ m = 16 := by omega
  rcases cases with rfl|rfl|rfl
  · exact all_12 s d r
  · exact all_14 s d r
  · exact all_16 s d r

theorem defect_iff (m : ℕ) (hm : 12 ≤ m) (he : Even m) (s d : ℕ) :
    realizes m s d ↔ rangeSD s d := by
  refine ⟨?_,attainable m hm he⟩
  rintro ⟨X,S,p,n,a,w⟩
  exact necessary_sd (by omega) a w

def possible (m s k : ℕ) : Prop :=
  ∃ (X : Type) (S : Triple X) (x y : X), Nat.card X = m ∧ S.NoShort ∧
    S.Apart x y ∧ (S.shared x y).ncard = s ∧ (S.domain x y).ncard = k

/-- With m exterior vertices and s common neighbours, k is a possible
number of choices exactly when it lies in the corresponding interval. -/
theorem spectrum (m s k : ℕ) (hm : 12 ≤ m) (he : Even m) :
    possible m s k ↔
    (s = 0 ∧ m-11 ≤ k ∧ k ≤ m-8) ∨
    (s = 1 ∧ m-11 ≤ k ∧ k ≤ m-7) ∨
    (s = 2 ∧ m-10 ≤ k ∧ k ≤ m-8) := by
  constructor
  · rintro ⟨X,S,x,y,rfl,a,xy,rfl,rfl⟩
    exact domain_cases (by omega) a xy
  intro r
  have sd : rangeSD s (m-k) := by unfold rangeSD; omega
  obtain ⟨X,S,p,n,a,x,y,xy,_,u,t⟩ := attainable m hm he sd
  have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by omega)
  have v := Set.ncard_add_ncard_compl (S.domain x y)
  exact ⟨X,S,x,y,n,a,xy,u,by omega⟩

end Seed.Triple

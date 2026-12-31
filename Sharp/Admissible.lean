import Sharp.Hamilton

/-!
# The two other local tests survive the star product
-/

open Sum
open scoped Classical

namespace Seed.Triple.Star

variable {X Y : Type*} {S : Triple X} {T : Triple Y}
  {p : X} {q : Y} {i j k : Colour}

theorem triangle_side (p : X) (q : Y) (T : Triple Y) (a : S.TriangleFree)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (x : Rest p) :
    step S T p q i (step S T p q j (inl x)) ≠ step S T p q k (inl x) := by
  intro e
  by_cases h : S.mate j x.val = p
  · have d : S.mate k x.val ≠ p := fun eq => S.disjoint jk _ (h.trans eq.symm)
    have f : T.mate i (port T q j).val ≠ q := fun eq =>
      T.disjoint ij q ((T.inv i).eq_iff.mp eq).symm
    rw [step_cross S T p q j x h,step_same S T p q k x d] at e
    have u := congrArg Sum.swap e
    rw [← step_swap] at u
    simp only [Sum.swap_inr,Sum.swap_inl] at u
    rw [step_same T S q p i _ f] at u
    contradiction
  · rw [step_same S T p q j x h] at e
    have u := congrArg (project p q) e
    rw [step_project,step_project] at u
    exact a i j k ij ik jk x.val u

theorem triangle (p : X) (q : Y) (a : S.TriangleFree) (b : T.TriangleFree) :
    (splice S T p q).TriangleFree := by
  rintro i j k ij ik jk (x|y) e
  · exact triangle_side p q T a ij ik jk x e
  · change step S T p q i (step S T p q j (inr y)) = step S T p q k (inr y) at e
    have u := congrArg Sum.swap e
    rw [← step_swap,← step_swap,← step_swap] at u
    exact triangle_side q p S b ij ik jk y u

theorem local_image (S : Triple X) (T : Triple Y) (p : X) (q : Y) (x : Rest p) :
    project p q '' (splice S T p q).neighbours (inl x) = S.neighbours x.val := by
  ext v
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(step_project S T p q i x).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,step_project S T p q i x⟩

theorem other_image (S : Triple X) (T : Triple Y) (p : X) (q : Y) (y : Rest q) :
    ∃ x, project p q '' (splice S T p q).neighbours (inr y) ⊆ {p,x} := by
  obtain ⟨i,h⟩ : ∃ i, ∀ j, T.mate j y.val = q → j = i := by
    by_cases ex : ∃ i, T.mate i y.val = q
    · obtain ⟨i,e⟩ := ex
      refine ⟨i,fun j d => ?_⟩
      by_contra ne
      exact T.disjoint ne _ (d.trans e.symm)
    · exact ⟨0,fun j d => (ex ⟨j,d⟩).elim⟩
  refine ⟨S.mate i p,?_⟩
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  change project p q (go T S q p j y).swap ∈ _
  by_cases e : T.mate j y.val = q
  · have eq := h j e
    subst j
    simp [go,e,project,port]
  · simp [go,e,project]

theorem diff_side (S : Triple X) (T : Triple Y) (p : X) (q : Y)
    (x : Rest p) (y : Rest q) :
    (splice S T p q).neighbours (inl x) ≠ (splice S T p q).neighbours (inr y) := by
  intro e
  obtain ⟨v,s⟩ := other_image S T p q y
  rw [← e,local_image] at s
  have l := Set.ncard_le_ncard s (Set.toFinite _)
  have u := Set.ncard_insert_le p ({v} : Set X)
  rw [Set.ncard_singleton] at u
  rw [S.neighbours_card] at l
  omega

theorem swap_image (S : Triple X) (T : Triple Y) (p : X) (q : Y) (z : Join p q) :
    Sum.swap '' (splice S T p q).neighbours z = (splice T S q p).neighbours z.swap := by
  ext v
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,step_swap S T p q i z⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,(step_swap S T p q i z).symm⟩

theorem twins (p : X) (q : Y) (a : S.TwinFree) (b : T.TwinFree) :
    (splice S T p q).TwinFree := by
  rintro (x|x) (y|y) e
  · have u := congrArg (Set.image (project p q)) e
    rw [local_image,local_image] at u
    exact congrArg inl (Subtype.ext (a u))
  · exact (diff_side S T p q x y e).elim
  · exact (diff_side S T p q y x e.symm).elim
  · have u := congrArg (Set.image Sum.swap) e
    rw [swap_image,swap_image,Sum.swap_inr,Sum.swap_inr] at u
    have v := congrArg (Set.image (project q p)) u
    rw [local_image,local_image] at v
    exact congrArg inr (Subtype.ext (b v))

theorem admissible (p : X) (q : Y) (hx : 8 ≤ Nat.card X) (hy : 8 ≤ Nat.card Y)
    (a : S.NoShort) (b : T.NoShort) : (splice S T p q).NoShort := by
  have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by omega)
  have := Nat.finite_of_card_ne_zero (show Nat.card Y ≠ 0 by omega)
  obtain ⟨ha,ta,wa⟩ := (S.noShort_iff hx).mp a
  obtain ⟨hb,tb,wb⟩ := (T.noShort_iff hy).mp b
  have h := size p q
  exact ((splice S T p q).noShort_iff (by omega)).mpr
    ⟨hamilton p q ha hb,triangle p q ta tb,twins p q wa wb⟩

end Seed.Triple.Star

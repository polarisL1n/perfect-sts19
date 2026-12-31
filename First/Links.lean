import First.Block

/-!
# Which pairs can acquire a short component?
-/

open Sum
open scoped Classical

universe u

namespace Seed.Triple

variable {X : Type u} {S : Triple X} {T : Set X} {U : Set (Point X)}
  {i j k : Colour} {x y : X}

/-- At an exterior pair, an old link bounds the number of exterior
vertices of a support by its number of centres. The other link already
supplies that many from its old edges. -/
theorem After.other (h : S.After T (inr x) U) (g : S.ClosedAt (inr y) U) :
    S.ClosedAt (inr x) U := by
  let C : Set Colour := {i | inl i ∈ U}
  let E : Set X := {v | inr v ∈ U}
  let f (z : X) (i : Colour) := S.mate i z
  have upper : E ⊆ f y '' C := by
    intro v hv
    obtain ⟨i,hi,e⟩ := g.colour hv
    exact ⟨i,hi,e⟩
  have lower : f x '' C ⊆ E := by
    rintro _ ⟨i,hi,rfl⟩
    exact h.edge hi
  have inject : Function.Injective (f x) := by
    intro i j he
    by_contra hij
    exact S.disjoint hij x he
  have fin : (f y '' C).Finite := (Set.toFinite C).image _
  have equal : f x '' C = E := by
    apply Set.eq_of_subset_of_ncard_le lower _ (fin.subset upper)
    rw [Set.ncard_image_of_injective _ inject]
    exact (Set.ncard_le_ncard upper fin).trans (Set.ncard_image_le (Set.toFinite C))
  rintro (i|z) hv
  · exact ⟨inr (S.mate i x),h.edge hv,rfl⟩
  · obtain ⟨i,hi,rfl⟩ := equal.symm.subset (show z ∈ E from hv)
    exact ⟨inl i,hi,rfl⟩

theorem after_exterior (hx : S.After T (inr x) U) (hy : S.After T (inr y) U)
    (hne : x ≠ y) : S.ClosedAt (inr x) U ∧ S.ClosedAt (inr y) U := by
  have h : S.ClosedAt (inr x) U := by
    by_cases h₁ : y ∈ T
    · exact hx.of_pair h₁ hne hy.away
    · exact hx.other (hy.of_outside h₁)
  exact ⟨h,hy.other h⟩

theorem After.in_block (h : S.After T (inr x) U) (hy : inr y ∈ U)
    (no : ∀ i, inl i ∉ U) : y ∈ T := by
  obtain ⟨v,hv,he⟩ := h _ hy
  cases v with
  | inl i => exact (no i hv).elim
  | inr z =>
    have h₁ : Added T (inr x) (inr y) (inr z) := he.resolve_left (by simp [link])
    obtain ⟨_,_,_,rfl⟩ := h₁
    simp

theorem mixed_centre (f : S.Free T) (hu : U.Nonempty) (g : S.ClosedAt (inl i) U)
    (h : S.After T (inr x) U) : ∃ j, inl j ∈ U := by
  by_contra! no
  obtain ⟨v,hv⟩ := hu
  cases v with
  | inl j => exact no j hv
  | inr y => exact f _ (h.in_block hv no) i (h.in_block (g.mate hv) no)

theorem new_endpoint (hf : S.TriangleFree) (hu : S.ClosedAt (inl i) U)
    (hx : S.After T (inr x) U) (hj : inl j ∈ U) (hij : i ≠ j) :
    x ∈ T ∧ S.mate i (S.mate j x) ∈ T := by
  obtain ⟨v,hv,he⟩ := hx _ (hu.mate (hx.edge hj))
  cases v with
  | inl k =>
    have e : S.mate k x = S.mate i (S.mate j x) := he.resolve_right (by simp [Added])
    by_cases hik : i = k
    · exact (hu.away (hik.symm ▸ hv)).elim
    by_cases hjk : j = k
    · subst k
      exact (S.ne i _ e.symm).elim
    exact (hf i j k hij hik hjk x e.symm).elim
  | inr z =>
    have e := he.resolve_left (by simp [link])
    obtain ⟨_,_,_,rfl⟩ := e
    simp

theorem twice_ne (S : Triple X) (h : i ≠ j) (x : X) :
    S.mate i (S.mate j x) ≠ x := by
  intro he
  exact S.disjoint h.symm x ((S.inv i).eq_iff.mp he)

theorem mixed_flag (ht : T.ncard = 3) (f : S.Free T) (hf : S.TriangleFree)
    (hu : U.Nonempty) (hi : S.ClosedAt (inl i) U) (hx : S.After T (inr x) U) :
    S.Flag T x i := by
  obtain ⟨j,hj⟩ := mixed_centre f hu hi hx
  obtain ⟨k,hk,hij,hik,hjk⟩ := hi.centre hj
  obtain ⟨hxt,hy⟩ := new_endpoint hf hi hx hj hij
  obtain ⟨_,hz⟩ := new_endpoint hf hi hx hk hik
  have hs : S.proposal x i j k ⊆ T := by
    simp [proposal,Set.insert_subset_iff,hxt,hy,hz]
  have hc : (S.proposal x i j k).ncard = 3 := by
    apply Set.ncard_eq_three.mpr
    exact ⟨x,_,_,(S.twice_ne hij x).symm,(S.twice_ne hik x).symm,
      (S.inv i).injective.ne (S.disjoint hjk x),rfl⟩
  have ft : T.Finite := Set.finite_of_ncard_ne_zero (by omega)
  exact ⟨j,k,hij,hik,hjk,(Set.eq_of_subset_of_ncard_le hs (by omega) ft).symm⟩

end Seed.Triple

import First.Links

/-!
# A finite test for adding an exterior triple
-/

open Sum
open scoped Classical

universe u

namespace Seed.Triple

variable {X : Type u} {S : Triple X} {T : Set X} {x : X} {i : Colour}

/-- A flag gives a simultaneous support on at most six vertices. -/
theorem Flag.support (h : S.Flag T x i) :
    ∃ U : Set (Point X), U.Nonempty ∧ S.After T (inl i) U ∧ S.After T (inr x) U ∧ U.ncard ≤ 6 := by
  obtain ⟨j,k,hij,hik,hjk,rfl⟩ := h
  let a := S.mate j x
  let b := S.mate k x
  let y := S.mate i a
  let z := S.mate i b
  let U : Set (Point X) := {inl j,inl k,inr a,inr b,inr y,inr z}
  have e : y ≠ z := (S.inv i).injective.ne (S.disjoint hjk x)
  have ey : S.mate i y = a := S.inv i a
  have ez : S.mate i z = b := S.inv i b
  refine ⟨U,⟨inl j,by simp [U]⟩,?_,?_,?_⟩
  · intro v hv
    simp only [U,Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨inl k,by simp [U],.inl ⟨hij,hik,hjk⟩⟩
    · exact ⟨inl j,by simp [U],.inl ⟨hik,hij,hjk.symm⟩⟩
    · exact ⟨inr y,by simp [U],.inl rfl⟩
    · exact ⟨inr z,by simp [U],.inl rfl⟩
    · exact ⟨inr a,by simp [U],.inl ey⟩
    · exact ⟨inr b,by simp [U],.inl ez⟩
  · intro v hv
    simp only [U,Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨inr a,by simp [U],.inl rfl⟩
    · exact ⟨inr b,by simp [U],.inl rfl⟩
    · exact ⟨inl j,by simp [U],.inl rfl⟩
    · exact ⟨inl k,by simp [U],.inl rfl⟩
    · exact ⟨inr z,by simp [U],
        .inr ⟨(S.twice_ne hij x).symm,(S.twice_ne hik x).symm,e,rfl⟩⟩
    · refine ⟨inr y,by simp [U],
        .inr ⟨(S.twice_ne hik x).symm,(S.twice_ne hij x).symm,e.symm,?_⟩⟩
      change ({x,y,z} : Set X) = {x,z,y}
      ext w
      simp [or_comm]
  · have h₁ := small_four (inr a : Point X) (inr b) (inr y) (inr z)
    have h₂ := Set.ncard_insert_le (inl k : Point X) {inr a,inr b,inr y,inr z}
    have h₃ := Set.ncard_insert_le (inl j : Point X) {inl k,inr a,inr b,inr y,inr z}
    unfold U
    omega

theorem extend_iff (hm : 8 ≤ Nat.card X) (h : S.NoShort)
    (ht : T.ncard = 3) (free : S.Free T) :
    S.Extend T ↔ ∀ x i, ¬ S.Flag T x i := by
  constructor
  · intro he x i hf
    obtain ⟨U,hu,hi,hx,hs⟩ := hf.support
    have := he (inl i) (inr x) (by simp) U hu hi hx
    omega
  · rintro no (i|x) (j|y) hne U hu hp hq
    · exact h _ _ hne U hu hp.centre hq.centre
    · exact (no y i (mixed_flag ht free (triangle_free hm h) hu hp.centre hq)).elim
    · exact (no x j (mixed_flag ht free (triangle_free hm h) hu hq.centre hp)).elim
    · obtain ⟨ha,hb⟩ := after_exterior hp hq fun e => hne (congrArg inr e)
      exact h _ _ hne U hu ha hb

end Seed.Triple

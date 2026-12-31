import PerfectSTS19.CycleGraph

/-!
# Transport across an embedding

Only the two edge maps on the actual vertices are inspected. The ambient
functions are unrestricted off the embedded vertex set.
-/

open scoped Classical

universe u v

namespace MatchingPair

variable {W : Type u} {A : Type v} (M : MatchingPair W)

theorem barrier_iff_image [Finite A] (e : W ↪ A) (R : Finset A) (f g : A → A)
    (hr : ∀ z, z ∈ R ↔ ∃ w, e w = z)
    (hf : ∀ w, f (e w) = e (M.f w)) (hg : ∀ w, g (e w) = e (M.g w)) :
    M.Barrier ↔
      ∀ T : Finset A, T ⊆ R → (∀ a ∈ T, f a ∈ T ∧ g a ∈ T) →
        T.card ≠ 4 ∧ T.card ≠ 6 ∧ T.card ≠ 8 := by
  have transfer : ∀ (U : Set W) (T : Finset A), e '' U = (T : Set A) →
      U.ncard = T.card ∧ (M.Closed U ↔ ∀ a ∈ T, f a ∈ T ∧ g a ∈ T) := by
    intro U T he
    have hm : ∀ w, e w ∈ T ↔ w ∈ U := by
      intro w
      change e w ∈ (T : Set A) ↔ _
      rw [← he]
      exact ⟨fun ⟨v,hv,hvw⟩ => e.injective hvw ▸ hv, fun hw => ⟨w,hw,rfl⟩⟩
    refine ⟨?_,?_⟩
    · rw [← Set.ncard_image_of_injective U e.injective,he,Set.ncard_coe_finset]
    · constructor
      · intro h a ha
        have hx : a ∈ e '' U := he.symm ▸ (show a ∈ (T : Set A) from ha)
        obtain ⟨w,hw,rfl⟩ := hx
        rw [hf,hg,hm,hm]
        exact h w hw
      · intro h w hw
        have ht := h _ ((hm w).mpr hw)
        rw [hf,hg,hm,hm] at ht
        exact ht
  constructor
  · intro h T ht hc
    let U := {w | e w ∈ T}
    have he : e '' U = (T : Set A) := by
      ext a
      refine ⟨?_,fun ha => ?_⟩
      · rintro ⟨w,hw,rfl⟩
        exact hw
      · obtain ⟨w,rfl⟩ := (hr a).mp (ht ha)
        exact ⟨w,ha,rfl⟩
    obtain ⟨hn,hc'⟩ := transfer _ _ he
    rw [← hn]
    exact h U (hc'.mpr hc)
  · intro h U hu
    let T := (e '' U).toFinite.toFinset
    have he : e '' U = (T : Set A) := by simp [T]
    obtain ⟨hn,hc⟩ := transfer _ _ he
    rw [hn]
    apply h T _ (hc.mp hu)
    intro a ha
    have hx : a ∈ e '' U := he.symm ▸ (show a ∈ (T : Set A) from ha)
    obtain ⟨w,_,rfl⟩ := hx
    exact (hr _).mpr ⟨w,rfl⟩

end MatchingPair

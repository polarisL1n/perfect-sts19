import PerfectSTS19.Seed

/-!
# A local criterion for three matchings

The exterior graph is cubic with a fixed proper edge colouring. A centre and an
exterior point detect a triangle. Two exterior points detect equal open
neighbourhoods, once every two colours form a spanning cycle.
-/

open Sum SimpleGraph
open scoped Classical

universe u

namespace Seed.Triple

variable {X : Type u} {S : Triple X} {i j k : Colour} {x y : X}
  {U : Set (Point X)}

theorem mixed (hf : S.TriangleFree) (i : Colour) (x : X) :
    S.Large (inl i) (inr x) := by
  intro T hT hi hx
  obtain ⟨j,hj⟩ := hx.some_colour hT
  obtain ⟨k,hk,hij,hik,hjk⟩ := hi.centre hj
  obtain ⟨l,hl,he⟩ := hx.colour (hi.mate (hx.edge hj))
  rcases three i j k hij hik hjk l with rfl | rfl | rfl
  · exact (hi.away hl).elim
  · exact (S.ne i _ he.symm).elim
  · exact (hf i j l hij hik hjk x he.symm).elim

theorem triangle_free (hm : 8 ≤ Nat.card X) (h : S.NoShort) : S.TriangleFree := by
  intro i j k hij hik hjk x he
  let a := S.mate j x
  let b := S.mate k x
  let T : Set (Point X) := {inl j,inl k,inr a,inr b}
  have hab : S.mate i a = b := he
  have hba : S.mate i b = a := (S.inv i).eq_iff.mpr hab.symm
  have hi : S.ClosedAt (inl i) T := by
    intro p hp
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨inl k,by simp [T],hij,hik,hjk⟩
    · exact ⟨inl j,by simp [T],hik,hij,hjk.symm⟩
    · exact ⟨inr b,by simp [T],hab⟩
    · exact ⟨inr a,by simp [T],hba⟩
  have hx : S.ClosedAt (inr x) T := by
    intro p hp
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨inr a,by simp [T],rfl⟩
    · exact ⟨inr b,by simp [T],rfl⟩
    · exact ⟨inl j,by simp [T],rfl⟩
    · exact ⟨inl k,by simp [T],rfl⟩
  have h₁ := h _ _ (by simp : (inl i : Point X) ≠ inr x) T ⟨inl j,by simp [T]⟩ hi hx
  have h₂ : T.ncard ≤ 4 := small_four _ _ _ _
  omega

/-- A two-colour square contradicts the Hamiltonian condition on those colours. -/
theorem no_square (hm : 8 ≤ Nat.card X) (hh : S.Hamilton) (hij : i ≠ j)
    (e : S.mate i x = S.mate j y) (e' : S.mate i y = S.mate j x) : False := by
  let R : Set X := {x,y,S.mate i x,S.mate i y}
  have h₁ : S.mate j (S.mate i x) = y := by rw [e,S.inv j y]
  have h₂ : S.mate j (S.mate i y) = x := by rw [e',S.inv j x]
  have he : R = Set.univ := by
    apply cover hij (hh i j hij) R ⟨x,by simp [R]⟩
    intro a ha
    simp only [R,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · rw [← e']; simp [R]
    · rw [← e]; simp [R]
    · rw [S.inv i x,h₁]; simp [R]
    · rw [S.inv i y,h₂]; simp [R]
  have hs : R.ncard ≤ 4 := small_four _ _ _ _
  rw [he,Set.ncard_univ] at hs
  omega

theorem all_colours (hm : 8 ≤ Nat.card X) (hh : S.Hamilton) (hne : x ≠ y)
    (hu : U.Nonempty) (hx : S.ClosedAt (inr x) U) (hy : S.ClosedAt (inr y) U) :
    ∀ i : Colour, inl i ∈ U := by
  obtain ⟨i,hi⟩ := hx.some_colour hu
  obtain ⟨j,hj,he⟩ := hy.colour (hx.edge hi)
  obtain ⟨k,hk,hf⟩ := hx.colour (hy.edge hi)
  have hij : i ≠ j := by
    rintro rfl
    exact hne ((S.inv _).injective he.symm)
  have hik : i ≠ k := by
    rintro rfl
    exact hne ((S.inv _).injective hf)
  have hjk : j ≠ k := by
    rintro rfl
    exact no_square hm hh hij he.symm hf.symm
  intro l
  rcases three i j k hij hik hjk l with rfl | rfl | rfl <;> assumption

theorem exterior (hm : 8 ≤ Nat.card X) (hh : S.Hamilton) (ht : S.TwinFree)
    (hne : x ≠ y) : S.Large (inr x) (inr y) := by
  intro T hu hx hy
  have hall := all_colours hm hh hne hu hx hy
  exfalso
  apply hne
  apply ht
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,_,he⟩ := hy.colour (hx.edge (hall i))
    exact ⟨j,he⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,_,he⟩ := hx.colour (hy.edge (hall i))
    exact ⟨j,he⟩

theorem twin_free (hm : 8 ≤ Nat.card X) (h : S.NoShort) : S.TwinFree := by
  intro x y he
  by_contra hne
  let T : Set (Point X) := Set.range inl ∪ inr '' S.neighbours x
  have hc : ∀ z : X, S.neighbours z = S.neighbours x → S.ClosedAt (inr z) T := by
    intro z hz p hp
    rcases hp with ⟨i,rfl⟩ | ⟨w,hw,rfl⟩
    · exact ⟨inr (S.mate i z), Or.inr ⟨_,hz ▸ (show S.mate i z ∈ S.neighbours z from
        ⟨i,rfl⟩),rfl⟩,rfl⟩
    · rw [← hz] at hw
      obtain ⟨i,rfl⟩ := hw
      exact ⟨inl i,Or.inl ⟨i,rfl⟩,rfl⟩
  have hs := h _ _ (show (inr x : Point X) ≠ inr y from fun e => hne (inr.inj e)) T
    ⟨inl 0,Or.inl ⟨0,rfl⟩⟩ (hc _ rfl) (hc _ he.symm)
  have bound : ∀ {A : Type u} (f : Colour → A), (Set.range f).ncard ≤ 3 := by
    intro A f
    rw [← Set.image_univ]
    apply (Set.ncard_image_le (Set.finite_univ)).trans
    simp [Colour]
  have hn : (S.neighbours x).ncard ≤ 3 := bound (fun i => S.mate i x)
  have hu : T.ncard ≤ 3 + (S.neighbours x).ncard := by
    have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by omega)
    apply (Set.ncard_union_le _ _).trans
    apply Nat.add_le_add
    · exact bound (inl : Colour → Point X)
    · exact Set.ncard_image_le (Set.toFinite _)
  omega

/-- A complete description of closed supports in a three-matching seed. -/
theorem noShort_iff (S : Triple X) (hm : 8 ≤ Nat.card X) :
    S.NoShort ↔ S.Hamilton ∧ S.TriangleFree ∧ S.TwinFree := by
  obtain ⟨_,_⟩ := Nat.card_pos_iff.mp (show 0 < Nat.card X by omega)
  constructor
  · intro h
    exact ⟨fun i j hij => (centres hij).mp (h _ _ (fun e => hij (inl.inj e))),
      triangle_free hm h,twin_free hm h⟩
  · rintro ⟨hc,hf,ht⟩ (i|x) (j|y) hne
    · have hij : i ≠ j := fun e => hne (congrArg inl e)
      exact (centres hij).mpr (hc i j hij)
    · exact mixed hf i y
    · exact (mixed hf j x).symm
    · exact exterior hm hc ht fun e => hne (congrArg inr e)

end Seed.Triple

import First.Criterion

/-!
# Orienting a witness to failure

A flag is a point of a triple together with the centre of its
short two-link cycle. For a given point the centre is unique.
-/

open scoped Classical

universe u

namespace Seed.Triple

variable {X : Type u} {S : Triple X} {T : Set X}
  {x y z : X} {i j k l : Colour}

theorem proposal_swap (S : Triple X) (x : X) (i j k : Colour) :
    S.proposal x i j k = S.proposal x i k j := by
  ext
  simp [proposal,or_comm]

theorem proposal_card (S : Triple X) (x : X)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (S.proposal x i j k).ncard = 3 :=
  Set.ncard_eq_three.mpr ⟨x,_,_,(S.twice_ne hij x).symm,(S.twice_ne hik x).symm,
    (S.inv i).injective.ne (S.disjoint hjk x),rfl⟩

theorem Flag.member (h : S.Flag T x i) : x ∈ T := by
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  simp [proposal]

theorem Flag.orient (h : S.Flag T x i) (hy : y ∈ T) (hne : x ≠ y) :
    ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ y = S.mate i (S.mate j x) ∧
      T = S.proposal x i j k := by
  obtain ⟨j,k,hij,hik,hjk,rfl⟩ := h
  simp only [proposal,Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with e | e | e
  · exact (hne e.symm).elim
  · exact ⟨j,k,hij,hik,hjk,e,rfl⟩
  · exact ⟨k,j,hik,hij,hjk.symm,e,S.proposal_swap x i j k⟩

theorem Flag.path (h : S.Flag T x i) (hy : y ∈ T) (hne : x ≠ y) :
    ∃ j, i ≠ j ∧ S.mate i y = S.mate j x := by
  obtain ⟨j,_,hij,_,_,e,_⟩ := h.orient hy hne
  exact ⟨j,hij,(S.inv i).eq_iff.mpr e⟩

theorem Flag.with_colours (h : S.Flag T x i)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : T = S.proposal x i j k := by
  obtain ⟨b,c,hib,hic,hbc,rfl⟩ := h
  rcases three i j k hij hik hjk b with e | e | e <;>
    rcases three i j k hij hik hjk c with g | g | g <;>
    subst b <;> subst c <;> first | contradiction | rfl | exact S.proposal_swap _ _ _ _

theorem Flag.unique_set (h : S.Flag T x i) {U : Set X} (g : S.Flag U x i) : T = U := by
  obtain ⟨j,k,hij,hik,hjk,rfl⟩ := h
  exact (g.with_colours hij hik hjk).symm

theorem six_bound {Y : Type*} (a b c d e f : Y) : ({a,b,c,d,e,f} : Set Y).ncard ≤ 6 := by
  have h₁ := small_four c d e f
  have h₂ := Set.ncard_insert_le b ({c,d,e,f} : Set Y)
  have h₃ := Set.ncard_insert_le a ({b,c,d,e,f} : Set Y)
  omega

/-- The two alternating length-three paths cannot have a common end. -/
theorem no_hex_two (hm : 8 ≤ Nat.card X) (hh : S.Hamilton)
    (hij : i ≠ j) (a : S.mate j (S.mate i (S.mate j x)) = y)
    (b : S.mate i (S.mate j (S.mate i x)) = y) : False := by
  let R : Set X := {x,S.mate i x,S.mate j x,S.mate i (S.mate j x),S.mate j (S.mate i x),y}
  have hi := (S.inv i).eq_iff.mpr b.symm
  have hj := (S.inv j).eq_iff.mpr a.symm
  have hu : R = Set.univ := by
    apply cover hij (hh i j hij) R ⟨x,by simp [R]⟩
    intro v hv
    simp only [R,Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · simp [R]
    · rw [S.inv i x]; simp [R]
    · rw [S.inv j x]; simp [R]
    · rw [a,S.inv i _]; simp [R]
    · rw [b,S.inv j _]; simp [R]
    · rw [hi,hj]; simp [R]
  have le : R.ncard ≤ 6 := six_bound _ _ _ _ _ _
  rw [hu,Set.ncard_univ] at le
  omega

theorem conflict (hm : 8 ≤ Nat.card X) (hh : S.Hamilton)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : S.Flag T x i) (g : S.Flag T x j) : False := by
  have u := h.with_colours hij hik hjk
  have v := g.with_colours hij.symm hjk hik
  have w : S.mate i (S.mate j x) ≠ S.mate j (S.mate i x) := by
    intro e
    have h₁ : S.mate j (S.mate i (S.mate j x)) = S.mate i x :=
      (S.inv j).eq_iff.mpr e
    exact no_square hm hh hij h₁.symm (S.inv i _)
  have a : S.mate j (S.mate i (S.mate j x)) = S.mate k x := by
    apply (S.inv j).eq_iff.mpr
    have r : S.mate i (S.mate j x) ∈ T := by rw [u]; simp [proposal]
    rw [v] at r
    simpa [proposal,S.twice_ne hij x,w] using r
  have b : S.mate i (S.mate j (S.mate i x)) = S.mate k x := by
    apply (S.inv i).eq_iff.mpr
    have r : S.mate j (S.mate i x) ∈ T := by rw [v]; simp [proposal]
    rw [u] at r
    simpa [proposal,S.twice_ne hij.symm x,w.symm] using r
  exact no_hex_two hm hh hij a b

theorem Flag.unique_colour (hm : 8 ≤ Nat.card X) (hh : S.Hamilton)
    (h : S.Flag T x i) (g : S.Flag T x j) : i = j := by
  obtain ⟨a,b,ha,hb,hab,e⟩ := h
  have h' : S.Flag T x i := ⟨a,b,ha,hb,hab,e⟩
  rcases three i a b ha hb hab j with rfl | rfl | rfl
  · rfl
  · exact (conflict hm hh ha hb hab h' g).elim
  · exact (conflict hm hh hb ha hab.symm h' g).elim

end Seed.Triple

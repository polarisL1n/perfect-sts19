import First.NewPoint

/-!
# The two-common-neighbour case

A two-colour square is impossible. After naming the colours suitably
the two paths therefore have colours i,j and j,k respectively.
-/

open scoped Classical

universe u

namespace Seed.Triple

variable {X : Type u} {S : Triple X} {x y z : X} {i j k : Colour}

theorem shared_two (hm : 8 ≤ Nat.card X) (hh : S.Hamilton)
    (h : S.Apart x y) (n : (S.shared x y).ncard = 2) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      S.mate i x = S.mate j y ∧ S.mate j x = S.mate k y := by
  have fin : (S.shared x y).Finite := (Set.finite_range _).subset
    (show S.shared x y ⊆ S.neighbours x from Set.inter_subset_left)
  obtain ⟨u,⟨i,ui⟩,⟨j,uj⟩⟩ := (Set.ncard_pos fin).mp (by omega)
  obtain ⟨v,⟨⟨a,va⟩,⟨b,vb⟩⟩,ne⟩ : ∃ v ∈ S.shared x y, u ≠ v := by
    by_contra! no
    have le := Set.ncard_le_ncard (s:=S.shared x y) (t:={u}) (fun v hv => (no v hv).symm)
    rw [Set.ncard_singleton] at le
    omega
  have p := ui.trans uj.symm
  have q := va.trans vb.symm
  have hij : i ≠ j := by rintro rfl; exact h.1 ((S.inv _).injective p)
  have hab : a ≠ b := by rintro rfl; exact h.1 ((S.inv _).injective q)
  have hia : i ≠ a := by rintro rfl; exact ne (ui.symm.trans va)
  have hjb : j ≠ b := by rintro rfl; exact ne (uj.symm.trans vb)
  by_cases d : j = a
  · subst a
    have hib : i ≠ b := by rintro rfl; exact no_square hm hh hij p q.symm
    exact ⟨i,j,b,hij,hib,hjb,p,q⟩
  · rcases three i j a hij hia d b with e | e | e
    · subst b
      exact ⟨a,i,j,hia.symm,Ne.symm d,hij,q,p⟩
    · exact (hjb e.symm).elim
    · exact (hab e.symm).elim

theorem end_hit (ht : S.TriangleFree)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (p : S.mate i x = S.mate j y) (q : S.mate j x = S.mate k y) :
    S.mate k (S.mate i x) ∈ S.atEnd x y := by
  have ha : S.Apart y (S.mate k (S.mate i x)) := by
    rw [p]
    exact apart_steps ht hjk.symm y
  refine ⟨⟨apart_steps ht hik.symm x,ha⟩,k,j,i,hjk.symm,hik.symm,hij.symm,?_⟩
  rw [proposal,q,S.inv k y]

theorem double_info (hm : 8 ≤ Nat.card X) (seed : S.NoShort)
    (h : S.Apart x y) (n : (S.shared x y).ncard = 2) :
    S.atNew x y ⊆ S.atEnd x y ∪ S.atEnd y x ∧
    2 ≤ (S.atEnd x y ∪ S.atEnd y x).ncard := by
  have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by omega)
  obtain ⟨hh,hf,ht⟩ := (S.noShort_iff hm).mp seed
  obtain ⟨i,j,k,hij,hik,hjk,p,q⟩ := shared_two hm hh h n
  let u := S.mate i x
  let v := S.mate j x
  let a := S.mate k u
  let b := S.mate i v
  have ha : a ∈ S.atEnd x y := end_hit hf hij hik hjk p q
  have hb : b ∈ S.atEnd y x := by
    change S.mate i (S.mate j x) ∈ _
    rw [q]
    exact end_hit hf hjk.symm hik.symm hij.symm q.symm p.symm
  constructor
  · rintro z ⟨hz,l,hl⟩
    rcases three i j k hij hik hjk l with e|e|e <;> subst l
    · exact Or.inl ((touched hz p hl hij hik hjk).symm ▸ ha)
    · exact Or.inl ((touched' hz p hl hij hik hjk).symm ▸ ha)
    · exact Or.inr ((touched' hz q hl hjk hij.symm hik.symm).symm ▸ hb)
  · have d : a ≠ b := by
      intro e
      have ax : x ≠ a := ha.1.1.1
      have ay : y ≠ a := ha.1.2.1
      have he : S.mate i v = a := e.symm
      exact S.disjoint hij x (common_three ht h.1 ax ay
        (near (rfl : S.mate i x = u)) (near p.symm) ⟨k,rfl⟩
        (near (rfl : S.mate j x = v)) (near q.symm) ⟨i,he⟩)
    rw [← Set.ncard_pair d]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl|rfl
    · exact Or.inl ha
    · exact Or.inr hb

end Seed.Triple

import First.Domains

/-!
# Witnesses anchored at the proposed third point
-/

open scoped Classical

universe u

namespace Seed.Triple

variable {X : Type u} {S : Triple X} {x y z w : X} {i j k : Colour}

theorem remaining (h : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k := by
  revert i j
  decide +kernel

theorem new_paths (h : S.Apart x y) (hz : z ∈ S.available x y)
    (f : S.Flag {x,y,z} z i) :
    ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ S.mate i x = S.mate j z ∧ S.mate i y = S.mate k z := by
  obtain ⟨j,k,hij,hik,hjk,e,eq⟩ := f.orient (y:=x) (by simp) hz.1.1.symm
  have b : y ∈ S.proposal z i j k := by rw [← eq]; simp
  simp only [proposal,Set.mem_insert_iff,Set.mem_singleton_iff,← e] at b
  have q := (b.resolve_left hz.2.1).resolve_left h.1.symm
  exact ⟨j,k,hij,hik,hjk,(S.inv i).eq_iff.mpr e,(S.inv i).eq_iff.mpr q⟩

theorem fixed_new (hm : 8 ≤ Nat.card X) (hh : S.Hamilton) (h : S.Apart x y)
    (hz : z ∈ S.available x y) (hw : w ∈ S.available x y)
    (f : S.Flag {x,y,z} z i) (g : S.Flag {x,y,w} w i) : z = w := by
  obtain ⟨j,k,hij,hik,hjk,p,q⟩ := new_paths h hz f
  obtain ⟨l,a,hil,hia,hla,r,t⟩ := new_paths h hw g
  rcases three i j k hij hik hjk l with E|E|E
  · exact (hil E.symm).elim
  · subst l
    exact (S.inv j).injective (p.symm.trans r)
  · subst l
    rcases three i j k hij hik hjk a with G|G|G
    · exact (hia G.symm).elim
    · subst a
      exact (no_square hm hh hjk (p.symm.trans r) (t.symm.trans q)).elim
    · exact (hla G.symm).elim

theorem new_bound (hm : 8 ≤ Nat.card X) (hh : S.Hamilton) (h : S.Apart x y) :
    (S.atNew x y).ncard ≤ (S.newColours x y).ncard := by
  apply count_by_relation (fun z i => S.Flag {x,y,z} z i)
  · rintro z ⟨hz,i,f⟩
    exact ⟨i,⟨z,hz,f⟩,f⟩
  · intro z hz w hw i
    exact fixed_new hm hh h hz.1 hw.1

theorem touched (hz : z ∈ S.available x y)
    (e : S.mate i x = S.mate j y) (f : S.Flag {x,y,z} z i)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    z = S.mate k (S.mate i x) := by
  obtain ⟨l,hil,p⟩ := f.path (y:=x) (by simp) hz.1.1.symm
  rcases three i j k hij hik hjk l with E|E|E
  · exact (hil E.symm).elim
  · subst l
    exact (hz.2.1 ((S.inv j).injective (e.symm.trans p))).elim
  · subst l
    exact (S.inv k).eq_iff.mp p.symm

theorem touched' (hz : z ∈ S.available x y)
    (e : S.mate i x = S.mate j y) (f : S.Flag {x,y,z} z j)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    z = S.mate k (S.mate i x) := by
  rw [e]
  apply touched (x:=y) (y:=x) ⟨hz.2,hz.1⟩ e.symm _ hij.symm hjk hik
  rw [Set.insert_comm]
  exact f

theorem few_colours (hm : 8 ≤ Nat.card X) (hh : S.Hamilton) (h : S.Apart x y)
    (common : (S.shared x y).Nonempty) :
    (S.newColours x y).ncard ≤ 2 := by
  obtain ⟨u,⟨i,hi⟩,⟨j,hj⟩⟩ := common
  have e := hi.trans hj.symm
  have hij : i ≠ j := by rintro rfl; exact h.1 ((S.inv _).injective e)
  obtain ⟨k,hik,hjk⟩ := remaining hij
  have ne : S.newColours x y ≠ Set.univ := by
    intro eq
    have a : i ∈ S.newColours x y := eq.symm ▸ Set.mem_univ _
    have b : j ∈ S.newColours x y := eq.symm ▸ Set.mem_univ _
    obtain ⟨z,hz,f⟩ := a
    obtain ⟨w,hw,g⟩ := b
    have E := (touched hz e f hij hik hjk).trans (touched' hw e g hij hik hjk).symm
    subst w
    exact hij (Flag.unique_colour hm hh f g)
  have lt := Set.ncard_lt_ncard (show S.newColours x y ⊂ Set.univ from
    Set.ssubset_univ_iff.mpr ne)
  rw [Set.ncard_univ,show Nat.card Colour = 3 by simp [Colour]] at lt
  omega

end Seed.Triple

import First.Flags

/-!
# Witnesses with different anchors

A collision occurs along a hexagon with equal colours on opposite edges.
A second witness automatically supplies a third one.
-/

open scoped Classical

universe u

namespace Seed.Triple

variable {X : Type u} {S : Triple X} {T : Set X}
  {x y z u v : X} {i j k l : Colour}

theorem neighbours_eq_of_three (hu : x ≠ y) (hv : x ≠ z) (hw : y ≠ z)
    (hx : x ∈ S.neighbours u) (hy : y ∈ S.neighbours u) (hz : z ∈ S.neighbours u) :
    S.neighbours u = {x,y,z} := by
  have sub : ({x,y,z} : Set X) ⊆ S.neighbours u := by
    simp [Set.insert_subset_iff,hx,hy,hz]
  have fin : (S.neighbours u).Finite := Set.finite_range _
  have le : (S.neighbours u).ncard ≤ 3 := by
    rw [neighbours, ← Set.image_univ]
    exact (Set.ncard_image_le (Set.finite_univ)).trans (by simp [Colour])
  have card : ({x,y,z} : Set X).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨_,_,_,hu,hv,hw,rfl⟩
  exact (Set.eq_of_subset_of_ncard_le sub (card.symm ▸ le) fin).symm

theorem common_three (ht : S.TwinFree) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a : x ∈ S.neighbours u) (b : y ∈ S.neighbours u) (c : z ∈ S.neighbours u)
    (d : x ∈ S.neighbours v) (e : y ∈ S.neighbours v) (f : z ∈ S.neighbours v) :
    u = v :=
  ht ((neighbours_eq_of_three hxy hxz hyz a b c).trans
      (neighbours_eq_of_three hxy hxz hyz d e f).symm)

theorem near (h : S.mate i x = y) : x ∈ S.neighbours y :=
  ⟨i,(S.inv i).eq_iff.mpr h.symm⟩

theorem other_colour (ht : S.TwinFree) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : S.mate i y = S.mate j x) (b : S.mate i z = S.mate k x)
    (g : S.Flag {x,y,z} y l) : l = j := by
  have hxy : x ≠ y := by rintro rfl; exact S.disjoint hij _ a
  have hxz : x ≠ z := by rintro rfl; exact S.disjoint hik _ b
  have hyz : y ≠ z := by rintro rfl; exact S.disjoint hjk _ (a.symm.trans b)
  obtain ⟨d,hld,p⟩ := g.path (show x ∈ ({x,y,z} : Set X) by simp) hxy.symm
  obtain ⟨e,hle,q⟩ := g.path (show z ∈ ({x,y,z} : Set X) by simp) hyz
  rcases three i j k hij hik hjk l with E | E | E
  · subst l
    have bad : x = y :=
      common_three ht (S.disjoint hij x) (S.disjoint hik x) (S.disjoint hjk x)
        ⟨i,rfl⟩ ⟨j,rfl⟩ ⟨k,rfl⟩ ⟨d,p.symm⟩ ⟨i,a⟩ ⟨e,q.symm.trans b⟩
    exact (hxy bad).elim
  · exact E
  · subst l
    have dj : d = j := by
      rcases three i j k hij hik hjk d with rfl|rfl|rfl
      · exact (S.disjoint hjk.symm _ (p.trans a)).elim
      · rfl
      · contradiction
    subst d
    have ei : e = i := by
      rcases three i j k hij hik hjk e with rfl|rfl|rfl
      · rfl
      · exact (hxz ((S.inv _).injective (p.trans q.symm))).elim
      · contradiction
    subst e
    exact (S.disjoint hjk x
      (common_three ht hxy hxz hyz (near (rfl : S.mate j x = _)) (near a)
       (near (q.trans a)) (near (rfl : S.mate k x = _)) (near p.symm) (near b))).elim

/-- Starting at x, follow j,i,k,j,i,k. The two three-step paths
from x close up exactly when this equation holds. -/
def Hex (S : Triple X) (x : X) (i j k : Colour) : Prop :=
  S.mate j (S.mate i (S.mate k x)) = S.mate k (S.mate i (S.mate j x))

theorem Hex.swap (h : S.Hex x i j k) : S.Hex x i k j := Eq.symm h

theorem second_flag (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    S.Flag (S.proposal x i j k) (S.mate i (S.mate j x)) j ↔ S.Hex x i j k := by
  let y := S.mate i (S.mate j x)
  let z := S.mate i (S.mate k x)
  have a : S.mate i y = S.mate j x := S.inv i _
  have hxz : x ≠ z := (S.twice_ne hik x).symm
  have hyz : y ≠ z := (S.inv i).injective.ne (S.disjoint hjk x)
  constructor
  · intro g
    obtain ⟨l,hjl,e⟩ := g.path (show z ∈ S.proposal x i j k by simp [proposal,z]) hyz
    rcases three i j k hij hik hjk l with E|E|E
    · subst l
      exact (hxz ((S.inv j).injective (e.trans a).symm)).elim
    · exact (hjl E.symm).elim
    · subst l
      exact e
  · intro he
    have b : S.mate j (S.mate k y) = z := (S.inv j).eq_iff.mpr (Eq.symm he)
    have c : S.mate j (S.mate i y) = x := by rw [a,S.inv j x]
    refine ⟨i,k,hij.symm,hjk,hik,?_⟩
    change ({x,y,z} : Set X) = {y,S.mate j (S.mate i y),S.mate j (S.mate k y)}
    rw [b,c,Set.insert_comm y x]

theorem identify_other (ht : S.TwinFree) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (g : S.Flag (S.proposal x i j k) (S.mate i (S.mate j x)) l) : l = j ∧ S.Hex x i j k := by
  have e := other_colour ht hij hik hjk (S.inv i (S.mate j x)) (S.inv i (S.mate k x)) g
  subst l
  exact ⟨rfl,(second_flag hij hik hjk).mp g⟩

end Seed.Triple

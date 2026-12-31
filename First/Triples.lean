import First.Neighbours

/-!
# Independent three-sets, with no ordering or distinguished point
-/

open scoped Classical
universe u

namespace Seed.Triple

variable {X : Type u} {S : Triple X} {T : Set X}

def independent (S : Triple X) : Set (Set X) := {T | T.ncard = 3 ∧ S.Free T}

def orderedFree (S : Triple X) : Set (X × X × X) := {p | p.2 ∈ S.rooted p.1}

def forget (p : X × X × X) : Set X := {p.1,p.2.1,p.2.2}

theorem forget_independent (p : X × X × X) (h : p ∈ S.orderedFree) :
    forget p ∈ S.independent := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨a,b,c⟩ := h
  exact ⟨Set.ncard_eq_three.mpr ⟨x,y,z,a.1,b.1,c.1,rfl⟩,free_of_apart a b c⟩

theorem forget_types [Finite X] (ht : T ∈ S.independent) (x : X) (hx : x ∈ T) :
    {p | (p ∈ S.orderedFree ∧ forget p = T) ∧ p.1 = x}.ncard = 2 := by
  have hp := count_pairs (T \ {x})
  have hs := Set.ncard_sdiff_singleton_add_one hx
  rw [ht.1] at hs
  rw [show (T \ {x}).ncard = 2 by omega] at hp
  have he : (distinctPairs (T \ {x})).ncard = 2 := by omega
  rw [← he]
  symm
  apply Set.ncard_congr (fun p _ => (x,p))
  · rintro ⟨y,z⟩ ⟨⟨hy,ny⟩,⟨hz,nz⟩,ne⟩
    change y ≠ x at ny
    change z ≠ x at nz
    change y ≠ z at ne
    have sub : ({x,y,z} : Set X) ⊆ T := by simp [Set.insert_subset_iff,hx,hy,hz]
    have card : ({x,y,z} : Set X).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨x,y,z,ny.symm,nz.symm,ne,rfl⟩
    exact ⟨⟨⟨Apart.of_free ht.2 hx hy ny.symm,Apart.of_free ht.2 hx hz nz.symm,
      Apart.of_free ht.2 hy hz ne⟩,Set.eq_of_subset_of_ncard_le sub (le_of_eq (ht.1.trans card.symm))⟩,rfl⟩
  · intro a b _ _ h
    exact congrArg Prod.snd h
  · rintro ⟨w,y,z⟩ ⟨⟨⟨a,b,c⟩,e⟩,h⟩
    change w = x at h
    subst w
    have hy : y ∈ T := by rw [← e]; simp [forget]
    have hz : z ∈ T := by rw [← e]; simp [forget]
    exact ⟨(y,z),⟨⟨hy,a.1.symm⟩,⟨hz,b.1.symm⟩,c.1⟩,rfl⟩

theorem independent_count [Finite X] (hm : 8 ≤ Nat.card X) (ht : S.TriangleFree) :
    S.independent.ncard * 6 = Nat.card X * ((Nat.card X-4)*(Nat.card X-8)+6) := by
  have one : S.orderedFree.ncard = S.independent.ncard * 6 := by
    apply by_constant forget (forget_independent (S:=S))
    intro T hT
    have base : ∀ p ∈ {p | p ∈ S.orderedFree ∧ forget p = T}, p.1 ∈ T := by
      intro p hp
      rw [← hp.2]
      simp [forget]
    rw [by_constant Prod.fst base 2 (forget_types hT),hT.1]
  rw [← one]
  have map : ∀ p ∈ S.orderedFree, p.1 ∈ (Set.univ : Set X) := fun _ _ => Set.mem_univ _
  have two := by_constant (s:=S.orderedFree) (t:=Set.univ) Prod.fst map
    ((Nat.card X-4)*(Nat.card X-8)+6)
  rw [Set.ncard_univ] at two
  apply two
  intro x _
  rw [← rooted_card hm ht x]
  symm
  apply Set.ncard_congr (fun q _ => (x,q))
  · intro q hq
    exact ⟨hq,rfl⟩
  · intro p q _ _ eq
    exact congrArg Prod.snd eq
  · rintro ⟨v,q⟩ ⟨h,he⟩
    change v = x at he
    subst v
    exact ⟨q,h,rfl⟩

end Seed.Triple

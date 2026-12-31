import First.Polygons
import First.Counting

/-!
# Ordered independent triples with one point prescribed

There are m-4 choices of a second point. Of the 3(m-4) coloured
edges directed out of these points, six return to the excluded set.
-/

open scoped Classical

universe u

namespace Seed.Triple

variable {X : Type u} {S : Triple X} {x y : X}

def choices (S : Triple X) (x : X) : Set X := {v | S.Apart x v}

theorem distinct_at (S : Triple X) (x : X) :
    Function.Injective (fun i => S.mate i x) := by
  intro i j e
  by_contra ne
  exact S.disjoint ne x e

theorem neighbours_card (S : Triple X) (x : X) : (S.neighbours x).ncard = 3 := by
  rw [neighbours,← Set.image_univ,Set.ncard_image_of_injective _ (S.distinct_at x)]
  simp [Colour]

theorem choices_eq (S : Triple X) (x : X) :
    S.choices x = (insert x (S.neighbours x))ᶜ := by
  ext v
  simp [choices,Apart,neighbours,ne_comm]

theorem choices_card [Finite X] (S : Triple X) (x : X) :
    (S.choices x).ncard = Nat.card X - 4 := by
  have h : x ∉ S.neighbours x := by rintro ⟨i,he⟩; exact S.ne i _ he
  rw [choices_eq,Set.ncard_compl,Set.ncard_insert_of_notMem h,neighbours_card]

def stubs (S : Triple X) (x : X) : Set (X × Colour) :=
  S.choices x ×ˢ Set.univ

def inside (S : Triple X) (x : X) : Set (X × Colour) :=
  {p | p ∈ S.stubs x ∧ S.mate p.2 p.1 ∈ S.choices x}

theorem exits_six (ht : S.TriangleFree) (x : X) :
    (S.stubs x \ S.inside x).ncard = 6 := by
  have base : (distinctPairs (Set.univ : Set Colour)).ncard = 6 := by
    have q := count_pairs (Set.univ : Set Colour)
    rw [Set.ncard_univ,show Nat.card Colour = 3 by simp [Colour]] at q
    omega
  rw [← base]
  symm
  apply Set.ncard_congr (fun p _ => (S.mate p.1 (S.mate p.2 x),p.1))
  · rintro ⟨i,j⟩ ⟨_,_,hij⟩
    refine ⟨⟨apart_steps ht hij x,Set.mem_univ _⟩,?_⟩
    intro hin
    exact hin.2.2 j (S.inv i _).symm
  · rintro ⟨i,j⟩ ⟨k,l⟩ _ _ he
    change (S.mate i (S.mate j x),i) = (S.mate k (S.mate l x),k) at he
    obtain ⟨a,rfl⟩ := Prod.mk.inj he
    exact Prod.ext rfl (S.distinct_at x ((S.inv i).injective a))
  · rintro ⟨v,i⟩ ⟨hp,hn⟩
    have free : S.Apart x v := hp.1
    have miss : S.mate i v ∉ S.choices x := fun h => hn ⟨hp,h⟩
    have ne : x ≠ S.mate i v := fun e => free.2 i ((S.inv i).eq_iff.mpr e)
    have p : ∃ j, S.mate j x = S.mate i v := by
      by_contra! h
      exact miss ⟨ne,h⟩
    obtain ⟨j,hj⟩ := p
    have hij : i ≠ j := by rintro rfl; exact free.1 ((S.inv _).injective hj)
    exact ⟨(i,j),⟨Set.mem_univ _,Set.mem_univ _,hij⟩,Prod.ext ((S.inv i).eq_iff.mpr hj) rfl⟩

def rooted (S : Triple X) (x : X) : Set (X × X) :=
  {p | S.Apart x p.1 ∧ S.Apart x p.2 ∧ S.Apart p.1 p.2}

theorem covered_pairs (S : Triple X) (x : X) :
    (S.inside x).ncard = (distinctPairs (S.choices x) \ S.rooted x).ncard := by
  apply Set.ncard_congr (fun p _ => (p.1,S.mate p.2 p.1))
  · rintro ⟨v,i⟩ ⟨hp,hv⟩
    exact ⟨⟨hp.1,hv,(S.ne i _).symm⟩,fun h => h.2.2.2 i rfl⟩
  · rintro ⟨v,i⟩ ⟨w,j⟩ _ _ h
    change (v,S.mate i v) = (w,S.mate j w) at h
    obtain ⟨rfl,e⟩ := Prod.mk.inj h
    exact Prod.ext rfl (S.distinct_at v e)
  · rintro ⟨v,w⟩ ⟨⟨a,b,c⟩,h⟩
    have p : ∃ i, S.mate i v = w := by
      by_contra! hm
      exact h ⟨a,b,c,hm⟩
    obtain ⟨i,rfl⟩ := p
    exact ⟨(v,i),⟨⟨a,Set.mem_univ _⟩,b⟩,rfl⟩

theorem rooted_card [Finite X] (hm : 8 ≤ Nat.card X) (ht : S.TriangleFree) (x : X) :
    (S.rooted x).ncard = (Nat.card X - 4)*(Nat.card X - 8) + 6 := by
  have ss : S.inside x ⊆ S.stubs x := fun _ h => h.1
  have sr : S.rooted x ⊆ distinctPairs (S.choices x) :=
    fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩
  have q := Set.ncard_sdiff_add_ncard_of_subset ss
  have r := Set.ncard_sdiff_add_ncard_of_subset sr
  have p := count_pairs (S.choices x)
  rw [exits_six ht,stubs,Set.ncard_prod,Set.ncard_univ,
    show Nat.card Colour = 3 by simp [Colour],choices_card] at q
  rw [← covered_pairs] at r
  rw [choices_card] at p
  have e : (Nat.card X - 4)*(Nat.card X - 4) =
      (Nat.card X - 4)*(Nat.card X - 8) + (Nat.card X - 4)*4 := by
    rw [← Nat.mul_add,show Nat.card X - 8 + 4 = Nat.card X - 4 by omega]
  omega

end Seed.Triple

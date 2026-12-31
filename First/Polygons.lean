import First.Hexagon

/-!
# The two small polygons

A factor is a fixed-point-free involution. Every pair of differently
coloured neighbours of a vertex is independent in a triangle-free seed.
-/

open scoped Classical

universe u

namespace Seed.Triple
variable {X : Type u} {S : Triple X} {T : Set X}
  {x y z : X} {i j k : Colour}

def Apart (S : Triple X) (x y : X) : Prop := x ≠ y ∧ ∀ i, S.mate i x ≠ y

theorem Apart.symm (h : S.Apart x y) : S.Apart y x :=
  ⟨h.1.symm,fun i he => h.2 i ((S.inv i).eq_iff.mpr he.symm)⟩

theorem Apart.of_free (h : S.Free T) (hx : x ∈ T) (hy : y ∈ T) (e : x ≠ y) :
    S.Apart x y := ⟨e,fun i d => h _ hx i (d.symm ▸ hy)⟩

theorem free_of_apart (a : S.Apart x y) (b : S.Apart x z) (c : S.Apart y z) :
    S.Free {x,y,z} := by
  intro v hv i
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv ⊢
  rcases hv with rfl|rfl|rfl
  · simp [S.ne,a.2 i,b.2 i]
  · simp [S.ne,a.symm.2 i,c.2 i]
  · simp [S.ne,b.symm.2 i,c.symm.2 i]

theorem apart_steps (ht : S.TriangleFree) (hij : i ≠ j) (x : X) :
    S.Apart x (S.mate i (S.mate j x)) := by
  refine ⟨(S.twice_ne hij x).symm,fun k e => ?_⟩
  by_cases a : i = k
  · subst k
    exact S.ne j x ((S.inv i).injective e).symm
  by_cases b : j = k
  · subst k
    exact S.ne i _ e.symm
  exact ht i j k hij a b x e.symm

theorem Hex.free (h : S.Hex x i j k) (ht : S.TriangleFree)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    S.Free (S.proposal x i j k) := by
  apply free_of_apart (apart_steps ht hij x) (apart_steps ht hik x)
  have e := (S.inv j).eq_iff.mp h
  rw [e]
  exact apart_steps ht hjk _

/-- A directed five-cycle with its uniquely coloured edge last. -/
def Pent (S : Triple X) (x : X) (i j k : Colour) : Prop :=
  S.mate j (S.mate i (S.mate j x)) = S.mate i (S.mate k x)

theorem Pent.excluded (h : S.Pent x i j k) : ¬ S.Free (S.proposal x i j k) := by
  intro hf
  apply hf (S.mate i (S.mate j x)) (by simp [proposal]) j
  rw [show S.mate j (S.mate i (S.mate j x)) = _ from h]
  simp [proposal]

theorem pent_of_excluded (ht : S.TriangleFree)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (nf : ¬ S.Free (S.proposal x i j k)) : S.Pent x i j k ∨ S.Pent x i k j := by
  by_contra! hn
  apply nf
  apply free_of_apart (apart_steps ht hij x) (apart_steps ht hik x)
  refine ⟨(S.inv i).injective.ne (S.disjoint hjk x),fun l e => ?_⟩
  rcases three i j k hij hik hjk l with E|E|E <;> subst l
  · rw [S.inv i _] at e
    exact ht i k j hik hij hjk.symm x e.symm
  · exact hn.1 e
  · exact hn.2 ((S.inv k).eq_iff.mpr e.symm)

theorem Pent.no_swap (h : S.Pent x i j k) (hjk : j ≠ k) : ¬ S.Pent x i k j := by
  intro g
  exact S.disjoint hjk (S.mate i (S.mate j x))
    (Eq.trans h ((S.inv k).eq_iff.mp g))

/-- Each directed key consists of a starting point and an ordered triple
of colours. Its first edge has colour j, the second colour i. -/
abbrev Key (X : Type u) := X × Colour × Colour × Colour

def Pentagons (S : Triple X) : Set (Key X) :=
  {p | let (x,i,j,k) := p; i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ S.Pent x i j k}

def Hexagons (S : Triple X) : Set (Key X) :=
  {p | let (x,i,j,k) := p; i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ S.Hex x i j k}

theorem colours (i : Colour) :
    i ≠ i+1 ∧ i ≠ i+2 ∧ i+1 ≠ i+2 := by revert i; decide +kernel

def candidate (S : Triple X) (p : X × Colour) :=
  S.proposal p.1 p.2 (p.2+1) (p.2+2)

theorem candidate_flag (S : Triple X) (x : X) (i : Colour) :
    S.Flag (S.candidate (x,i)) x i :=
  ⟨i+1,i+2,(colours i).1,(colours i).2.1,(colours i).2.2,rfl⟩

theorem candidate_eq (S : Triple X) (x : X)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    S.candidate (x,i) = S.proposal x i j k :=
  (S.candidate_flag x i).with_colours hij hik hjk

theorem candidate_size (S : Triple X) (p : X × Colour) :
    (S.candidate p).ncard = 3 :=
  S.proposal_card p.1 (colours p.2).1 (colours p.2).2.1 (colours p.2).2.2

theorem Flag.candidate (h : S.Flag T x i) : T = S.candidate (x,i) :=
  h.unique_set (S.candidate_flag x i)

end Seed.Triple

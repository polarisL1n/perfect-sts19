import First.Branching

/-!
# All three flag tests from walks starting at the fixed pair

The middle flag is written in reverse. This orientation only needs
two-step walks starting at x and y, even for a flag at the third point.
-/

namespace Seed.Triple

variable {X : Type*} {S : Triple X} {x y z : X}

def fromEnd (S : Triple X) (x y z : X) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    y = S.mate i (S.mate j x) ∧ z = S.mate i (S.mate k x)

def fromThird (S : Triple X) (x y z : X) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    z = S.mate j (S.mate i x) ∧ z = S.mate k (S.mate i y)

def rejected (S : Triple X) (x y z : X) : Prop :=
  S.fromEnd x y z ∨ S.fromEnd y x z ∨ S.fromThird x y z

theorem fromEnd_iff (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :
    S.fromEnd x y z ↔ ∃ i, S.Flag {x,y,z} x i := by
  constructor
  · rintro ⟨i,j,k,ij,ik,jk,rfl,rfl⟩
    exact ⟨i,j,k,ij,ik,jk,rfl⟩
  rintro ⟨i,f⟩
  obtain ⟨j,k,ij,ik,jk,u,e⟩ := f.orient (show y ∈ ({x,y,z} : Set X) by simp) a
  have t : z ∈ S.proposal x i j k := by rw [← e]; simp
  simp only [proposal,Set.mem_insert_iff,Set.mem_singleton_iff,← u] at t
  exact ⟨i,j,k,ij,ik,jk,u,(t.resolve_left b.symm).resolve_left c.symm⟩

theorem reverse_two (S : Triple X) (i j : Colour) (x y : X) :
    x = S.mate i (S.mate j y) ↔ y = S.mate j (S.mate i x) := by
  rw [← (S.inv i).eq_iff,← (S.inv j).eq_iff]
  exact eq_comm

theorem fromThird_iff (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :
    S.fromThird x y z ↔ ∃ i, S.Flag {x,y,z} z i := by
  have e : ({x,y,z} : Set X) = {z,x,y} := by ext w; simp [or_comm,or_left_comm]
  rw [e,← fromEnd_iff b.symm c.symm a]
  constructor
  · rintro ⟨i,j,k,ij,ik,jk,u,v⟩
    exact ⟨i,j,k,ij,ik,jk,(S.reverse_two _ _ _ _).mpr u,(S.reverse_two _ _ _ _).mpr v⟩
  · rintro ⟨i,j,k,ij,ik,jk,u,v⟩
    exact ⟨i,j,k,ij,ik,jk,(S.reverse_two _ _ _ _).mp u,(S.reverse_two _ _ _ _).mp v⟩

theorem domain_paths (hm : 8 ≤ Nat.card X) (a : S.NoShort) (h : S.Apart x y) :
    z ∈ S.domain x y ↔ S.Apart x z ∧ S.Apart y z ∧ ¬ S.rejected x y z := by
  by_cases av : z ∈ S.available x y
  · have eq : (z ∈ S.available x y \ S.domain x y) ↔ S.rejected x y z := by
      rw [failed_equals hm a h]
      have av' : z ∈ S.available y x := ⟨av.2,av.1⟩
      simp only [Set.mem_union, atEnd, atNew, Set.mem_ofPred_eq, av, av', true_and, rejected,
        fromEnd_iff h.1 av.1.1 av.2.1, fromEnd_iff h.1.symm av.2.1 av.1.1,
        fromThird_iff h.1 av.1.1 av.2.1, or_assoc]
    rw [Set.mem_sdiff] at eq
    exact ⟨fun g => ⟨av.1,av.2,fun e => (eq.mpr e).2 g⟩,
      fun r => by by_contra neg; exact r.2.2 (eq.mp ⟨av,neg⟩)⟩
  exact ⟨fun g => (av g.1).elim,fun r => (av ⟨r.1,r.2.1⟩).elim⟩

end Seed.Triple

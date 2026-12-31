import Sharp.Spectrum

/-!
# A finite certificate for individual and simultaneous examples

We have to witness twelve possible combinations. This file proves the
small finite tests sound for the general seed and domain definitions.
The witness data carry no proof obligations beyond kernel reduction.
-/

open SimpleGraph

namespace Seed.Triple.Demo

variable {m : ℕ} [NeZero m] (S : Triple (Fin m))

/-- Alternating factors around a polygon, and a third factor recorded in base 32.
The Triple fields are checked separately on every instance. -/
def lookup (m : ℕ) [NeZero m] (code : ℕ) (i : Colour) (x : Fin m) : Fin m :=
  Fin.ofNat m (if i.val = 0 then x.val ^^^ 1
    else if i.val = 1 then (if x.val % 2 = 0 then x.val + m - 1 else x.val + 1)
    else (code / 32^x.val) % 32)

def travel (i j : Colour) : ℕ → Fin m
  | 0 => 0
  | n+1 => S.mate (if n%2 = 0 then i else j) (travel i j n)

theorem travels {i j : Colour} (h : i ≠ j) (n : ℕ) :
    (S.pair h).graph.Reachable 0 (travel S i j n) := by
  induction n with
  | zero => exact .refl _
  | succ k ih =>
    rw [travel]
    split
    · exact ih.trans ((S.pair h).left_adj _).reachable
    · exact ih.trans ((S.pair h).right_adj _).reachable

def seedOK : Prop :=
  (∀ i j, i ≠ j → ∀ x, ∃ t : Fin m, travel S i j t.val = x) ∧
  S.TriangleFree ∧ (∀ x y, x ≠ y → ∃ i, ∀ j, S.mate i x ≠ S.mate j y)

instance : Decidable (seedOK S) := by unfold seedOK TriangleFree; infer_instance

theorem seed_sound (hm : 8 ≤ m) (a : seedOK S) : S.NoShort := by
  apply (S.noShort_iff (by simpa using hm)).mpr
  refine ⟨?_,a.2.1,?_⟩
  · intro i j h
    refine ⟨?_⟩
    intro x y
    obtain ⟨r,hr⟩ := a.1 i j h x
    obtain ⟨s,hs⟩ := a.1 i j h y
    rw [← hr,← hs]
    exact (travels S h r.val).symm.trans (travels S h s.val)
  · intro x y eq
    by_contra ne
    obtain ⟨i,hi⟩ := a.2.2 x y ne
    have p : S.mate i x ∈ S.neighbours y := eq ▸ (show S.mate i x ∈ S.neighbours x from ⟨i,rfl⟩)
    obtain ⟨j,e⟩ := p
    exact hi j e.symm

def freeAt (x y z : Fin m) : Prop := S.Apart x z ∧ S.Apart y z ∧ ¬ S.rejected x y z

instance decApart (x y : Fin m) : Decidable (S.Apart x y) := by unfold Apart; infer_instance
instance (x y z : Fin m) : Decidable (freeAt S x y z) := by
  unfold freeAt rejected fromEnd fromThird
  infer_instance

def meet (x y z : Fin m) : Prop := (∃ i, S.mate i x = z) ∧ ∃ j, S.mate j y = z

instance (x y z : Fin m) : Decidable (meet S x y z) := by unfold meet; infer_instance

def test (x y p : Fin m) (s d : ℕ) : Prop :=
  S.Apart x y ∧ freeAt S x y p ∧
  (Finset.univ.filter (meet S x y)).card = s ∧
  (Finset.univ.filter (fun z => ¬ freeAt S x y z)).card = d

instance (x y p : Fin m) (s d : ℕ) : Decidable (test S x y p s d) := by
  unfold test
  infer_instance

omit [NeZero m] in
theorem checked (hm : 8 ≤ m) (a : S.NoShort) {x y p : Fin m} {s d : ℕ}
    (ok : test S x y p s d) : S.exhibits p s d := by
  obtain ⟨xy,good,c,t⟩ := ok
  have paths (z) : z ∈ S.domain x y ↔ freeAt S x y z :=
    domain_paths (by simpa using hm) a xy
  have e : S.shared x y = ↑(Finset.univ.filter (meet S x y)) := by
    ext z
    simp only [shared,neighbours,Set.mem_inter_iff,Set.mem_range,Finset.mem_coe,
      Finset.mem_filter,Finset.mem_univ,true_and,meet]
  have f : (S.domain x y)ᶜ = ↑(Finset.univ.filter (fun z => ¬ freeAt S x y z)) := by
    ext z
    simp only [Set.mem_compl_iff,paths,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨x,y,xy,(paths p).mpr good,?_,?_⟩
  · rw [e,Set.ncard_coe_finset]
    exact c
  · rw [f,Set.ncard_coe_finset]
    exact t

end Seed.Triple.Demo

import Sharp.Projection

/-!
# The defect of a first branching domain

The defect d is the size of the complement of the domain, including the
two endpoints. Both d and the number s of common neighbours are invariant
under expansion at a permitted third point. A common permitted point
allows simultaneous expansion for any number of witnessed pairs.
-/

open Sum

namespace Seed.Triple

variable {X Y : Type*} {S : Triple X} {T : Triple Y} {p : X} {q : Y}

def exhibits (S : Triple X) (p : X) (s d : ℕ) : Prop :=
  ∃ x y, S.Apart x y ∧ p ∈ S.domain x y ∧
    (S.shared x y).ncard = s ∧ ((S.domain x y)ᶜ).ncard = d

def rangeSD (s d : ℕ) : Prop :=
  (s = 0 ∧ 8 ≤ d ∧ d ≤ 11) ∨ (s = 1 ∧ 7 ≤ d ∧ d ≤ 11) ∨ (s = 2 ∧ 8 ≤ d ∧ d ≤ 10)

def realizes (m s d : ℕ) : Prop :=
  ∃ (X : Type) (S : Triple X) (p : X), Nat.card X = m ∧ S.NoShort ∧ S.exhibits p s d

def joint (m : ℕ) : Prop :=
  ∃ (X : Type) (S : Triple X) (p : X), Nat.card X = m ∧ S.NoShort ∧
    ∀ s d, rangeSD s d → S.exhibits p s d

theorem necessary_sd {s d : ℕ} (h : 12 ≤ Nat.card X) (a : S.NoShort)
    (w : S.exhibits p s d) : rangeSD s d := by
  have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by omega)
  obtain ⟨x,y,xy,_,u,v⟩ := w
  have bound := domain_cases (by omega) a xy
  have sum := Set.ncard_add_ncard_compl (S.domain x y)
  unfold rangeSD
  dsimp only at bound
  omega

namespace Star

theorem count_preimage [Finite X] [Finite Y] (q : Y) {A : Set X} (h : p ∉ A) :
    (project p q ⁻¹' A).ncard = A.ncard := by
  have inj : Set.InjOn (project p q) (project p q ⁻¹' A) := by
    intro x hx y _ eq
    exact project_inj (fun e => h (e ▸ (show project p q x ∈ A from hx))) eq
  have img : project p q '' (project p q ⁻¹' A) = A := by
    refine Set.Subset.antisymm (Set.image_preimage_subset _ _) ?_
    intro x hx
    have ne : x ≠ p := fun h' => h (h' ▸ hx)
    exact ⟨inl ⟨x,ne⟩,hx,rfl⟩
  exact inj.ncard_image.symm.trans (congrArg Set.ncard img)

theorem neighbour_proj {x : Rest p} (T : Triple Y) (q : Y)
    (h : S.Apart x.val p) (z : Join p q) :
    z ∈ (splice S T p q).neighbours (inl x) ↔ project p q z ∈ S.neighbours x.val := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,(step_project S T p q i x).symm⟩
  · rintro ⟨i,e⟩
    have t := step_project S T p q i x
    exact ⟨i,project_inj (fun u => h.2 i (t.symm.trans u)) (t.trans e)⟩

theorem shared_count [Finite X] [Finite Y] {x y : Rest p} (T : Triple Y) (q : Y)
    (a : S.Apart x.val p) (b : S.Apart y.val p) :
    ((splice S T p q).shared (inl x) (inl y)).ncard =
      (S.shared x.val y.val).ncard := by
  have eq : (splice S T p q).shared (inl x) (inl y) =
      project p q ⁻¹' S.shared x.val y.val := by
    ext z
    simp only [shared,Set.mem_inter_iff,Set.mem_preimage,
      neighbour_proj T q a,neighbour_proj T q b]
  rw [eq]
  exact count_preimage q (fun h => by obtain ⟨i,e⟩ := h.1; exact a.2 i e)

theorem expand (q : Y) (hx : 8 ≤ Nat.card X) (hy : 8 ≤ Nat.card Y)
    (a : S.NoShort) (b : T.NoShort) {s d : ℕ} (w : S.exhibits p s d)
    (v : Rest q) : (splice S T p q).exhibits (inr v) s d := by
  have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by omega)
  have := Nat.finite_of_card_ne_zero (show Nat.card Y ≠ 0 by omega)
  obtain ⟨x,y,xy,good,u,t⟩ := w
  let l : Rest p := ⟨x,good.1.1.1⟩
  let r : Rest p := ⟨y,good.1.2.1⟩
  have ax : S.Apart l.val p := good.1.1
  have ay : S.Apart r.val p := good.1.2
  have e := domain_preimage (x := l) (y := r) q hx hy a b xy good
  refine ⟨inl l,inl r,(apart_proj T q ax (inl r)).mpr xy,?_,
    (shared_count T q ax ay).trans u,?_⟩
  · rw [e]
    exact good
  · rw [e,← Set.preimage_compl]
    exact (count_preimage (p := p) (A := (S.domain x y)ᶜ) q (fun h => h good)).trans t

theorem grow {m n s d : ℕ} (hm : 8 ≤ m) (hn : 8 ≤ n)
    (r : realizes m s d) (Y : Type) (T : Triple Y) (q : Y)
    (hy : Nat.card Y = n) (b : T.NoShort) : realizes (m+n-2) s d := by
  obtain ⟨X,S,p,hx,a,w⟩ := r
  have xh : 8 ≤ Nat.card X := hx.symm ▸ hm
  have yh : 8 ≤ Nat.card Y := hy.symm ▸ hn
  have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by omega)
  have := Nat.finite_of_card_ne_zero (show Nat.card Y ≠ 0 by omega)
  exact ⟨Join p q,splice S T p q,inr (port T q 0),by have := size p q; omega,
    admissible p q xh yh a b,expand q xh yh a b w _⟩

theorem grow_joint {m n : ℕ} (hm : 8 ≤ m) (hn : 8 ≤ n)
    (r : joint m) (Y : Type) (T : Triple Y) (q : Y)
    (hy : Nat.card Y = n) (b : T.NoShort) : joint (m+n-2) := by
  obtain ⟨X,S,p,hx,a,w⟩ := r
  have xh : 8 ≤ Nat.card X := hx.symm ▸ hm
  have yh : 8 ≤ Nat.card Y := hy.symm ▸ hn
  have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by omega)
  have := Nat.finite_of_card_ne_zero (show Nat.card Y ≠ 0 by omega)
  exact ⟨Join p q,splice S T p q,inr (port T q 0),by have := size p q; omega,
    admissible p q xh yh a b,fun s d h => expand q xh yh a b (w s d h) _⟩

end Star
end Seed.Triple

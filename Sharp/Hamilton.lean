import Sharp.Splice
import Sharp.Puncture

/-!
# Joining two punctured Hamilton cycles
-/

open Sum
namespace Seed.Triple.Star

variable {X Y : Type*} [Finite X] [Finite Y] {S : Triple X} {T : Triple Y}
  {p : X} {q : Y} {i j : Colour} {U : Set (Join p q)}

omit [Finite Y] in
theorem side_closed (a : S.Hamilton) (h : i ≠ j)
    (c : ∀ z ∈ U, step S T p q i z ∈ U ∧ step S T p q j z ∈ U)
    (x : Rest p) (hx : inl x ∈ U) : ∀ z : Rest p, inl z ∈ U := by
  let W : Set X := {v | ∃ hv : v ≠ p, (inl ⟨v,hv⟩ : Join p q) ∈ U}
  have out : p ∉ W := fun ⟨h,_⟩ => h rfl
  have ne : W.Nonempty := ⟨x.val,x.property,hx⟩
  have close (k : Colour) (hk : ∀ z ∈ U, step S T p q k z ∈ U) :
      ∀ v ∈ W, S.mate k v ≠ p → S.mate k v ∈ W := by
    rintro v ⟨hv,hm⟩ e
    refine ⟨e,?_⟩
    have b := hk _ hm
    rw [step_same S T p q k ⟨v,hv⟩ e] at b
    exact b
  have all := (S.pair h).puncture (a i j h) out ne
    (close i fun z hz => (c z hz).1) (close j fun z hz => (c z hz).2)
  intro z
  obtain ⟨_,b⟩ := all z.val z.property
  exact b

theorem both_sides (a : S.Hamilton) (b : T.Hamilton) (h : i ≠ j)
    (c : ∀ z ∈ U, step S T p q i z ∈ U ∧ step S T p q j z ∈ U)
    (ne : U.Nonempty) : ∀ z, z ∈ U := by
  let V : Set (Join q p) := Sum.swap ⁻¹' U
  have d : ∀ z ∈ V, step T S q p i z ∈ V ∧ step T S q p j z ∈ V := by
    intro z hz
    change (step T S q p i z).swap ∈ U ∧ (step T S q p j z).swap ∈ U
    rw [← step_swap,← step_swap]
    exact c _ hz
  have left := side_closed a h c
  have right : ∀ x : Rest q, inr x ∈ U → ∀ y : Rest q, inr y ∈ U := by
    intro x hx y
    exact side_closed b h d x hx y
  have ports : inl (port S p i) ∈ U ∧ inr (port T q i) ∈ U := by
    obtain ⟨x,hx⟩ := ne
    cases x with
    | inl x =>
      have u := left x hx (port S p i)
      have v := (c _ u).1
      rw [step_port] at v
      exact ⟨u,v⟩
    | inr y =>
      have v := right y hx (port T q i)
      have u := (d (inl (port T q i)) v).1
      rw [step_port] at u
      exact ⟨u,v⟩
  rintro (x|y)
  · exact left _ ports.1 x
  · exact right _ ports.2 y

theorem hamilton (p : X) (q : Y) (a : S.Hamilton) (b : T.Hamilton) :
    (splice S T p q).Hamilton := by
  intro i j h
  let M := (splice S T p q).pair h
  have : Nonempty (Join p q) := ⟨inl (port S p i)⟩
  change M.graph.Connected
  refine ⟨?_⟩
  intro x y
  let C := M.graph.connectedComponentMk x
  have all := both_sides (p := p) (q := q) a b h
    (U := C.supp) (M.component_closed C) C.nonempty_supp
  exact SimpleGraph.ConnectedComponent.exact ((C.mem_supp_iff y).mp (all y)).symm

end Seed.Triple.Star

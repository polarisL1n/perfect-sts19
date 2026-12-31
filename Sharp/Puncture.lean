import PerfectSTS19.Matching

/-!
# Deleting one vertex leaves a connected path

A nonempty subset of a two-colour Hamilton cycle closed except for
a deleted vertex contains every other vertex. A colour leads to the
deleted vertex exactly when the subset has odd cardinality.
-/

open scoped Classical

namespace MatchingPair

variable {X : Type*} [Finite X] (M : MatchingPair X) {p : X} {U : Set X}

theorem exit_iff (f : X → X) (hi : Function.Involutive f)
    (adj : ∀ x, M.graph.Adj x (f x)) (out : p ∉ U)
    (closed : ∀ x ∈ U, f x ≠ p → f x ∈ U) :
    f p ∈ U ↔ ¬ Even U.ncard := by
  let := Fintype.ofFinite X
  have ev (V : Set X) (cl : ∀ x ∈ V, f x ∈ V) : Even V.ncard := by
    have hm := M.colour_matching f hi adj cl
    rw [Set.ncard_eq_toFinset_card']
    exact hm.even_card
  constructor
  · intro hp he
    have hv : Even (insert p U).ncard := by
      apply ev
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl|hx
      · exact Set.mem_insert_of_mem _ hp
      by_cases h : f x = p
      · exact Set.mem_insert_iff.mpr (.inl h)
      exact Set.mem_insert_of_mem _ (closed x hx h)
    rw [Set.ncard_insert_of_notMem out] at hv
    have a := Nat.even_iff.mp he
    have b := Nat.even_iff.mp hv
    omega
  · intro ho
    by_contra hp
    refine ho (ev U ?_)
    intro x hx
    apply closed x hx
    intro e
    exact hp ((hi.eq_iff.mp e) ▸ hx)

theorem puncture (conn : M.graph.Connected) (out : p ∉ U) (ne : U.Nonempty)
    (cf : ∀ x ∈ U, M.f x ≠ p → M.f x ∈ U)
    (cg : ∀ x ∈ U, M.g x ≠ p → M.g x ∈ U) :
    ∀ x, x ≠ p → x ∈ U := by
  have parity := (M.exit_iff M.f M.fi M.left_adj out cf).trans
    (M.exit_iff M.g M.gi M.right_adj out cg).symm
  obtain ⟨a,ha⟩ := ne
  have hit : M.f p ∈ U := by
    by_contra nh
    have other : M.g p ∉ U := fun h => nh (parity.mpr h)
    have cl : M.Closed U := fun x hx =>
      ⟨cf x hx (fun e => nh ((M.fi.eq_iff.mp e) ▸ hx)),
       cg x hx (fun e => other ((M.gi.eq_iff.mp e) ▸ hx))⟩
    exact out (M.closed_reachable cl ha (conn.preconnected a p))
  have cl : M.Closed (insert p U) := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact ⟨Set.mem_insert_of_mem _ hit,Set.mem_insert_of_mem _ (parity.mp hit)⟩
    constructor
    · by_cases h : M.f x = p
      · exact Set.mem_insert_iff.mpr (.inl h)
      exact Set.mem_insert_of_mem _ (cf x hx h)
    · by_cases h : M.g x = p
      · exact Set.mem_insert_iff.mpr (.inl h)
      exact Set.mem_insert_of_mem _ (cg x hx h)
  intro x hx
  have mem := M.closed_reachable cl (Set.mem_insert_of_mem _ ha) (conn.preconnected a x)
  exact (Set.mem_insert_iff.mp mem).resolve_left hx

end MatchingPair

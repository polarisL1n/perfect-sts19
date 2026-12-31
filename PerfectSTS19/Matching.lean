import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Two disjoint matchings

All results in this module apply to an arbitrary vertex type. In particular,
evenness is obtained from an actual matching subgraph on each closed set.
-/

open SimpleGraph
open scoped Classical

universe u

/-- Two fixed-point-free involutions with no common edge. -/
structure MatchingPair (W : Type u) where
  f : W → W
  g : W → W
  fi : Function.Involutive f
  gi : Function.Involutive g
  fn : ∀ x, f x ≠ x
  gn : ∀ x, g x ≠ x
  sep : ∀ x, f x ≠ g x

namespace MatchingPair

variable {W : Type u} (M : MatchingPair W) {U : Set W} {x y : W}

/-- The simple graph made of both edge colours. -/
def graph : SimpleGraph W where
  Adj a b := M.f a = b ∨ M.g a = b
  symm := ⟨by
    intro a b h
    rcases h with rfl | rfl
    · exact .inl (M.fi a)
    · exact .inr (M.gi a)⟩
  loopless := ⟨fun a h => h.elim (M.fn a) (M.gn a)⟩

theorem left_adj (a : W) : M.graph.Adj a (M.f a) := .inl rfl
theorem right_adj (a : W) : M.graph.Adj a (M.g a) := .inr rfl

theorem neighbours (a : W) : M.graph.neighborSet a = {M.f a,M.g a} := by
  ext b
  simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  change (M.f a = b ∨ M.g a = b) ↔ _
  exact or_congr eq_comm eq_comm

theorem degree_two (a : W) : (M.graph.neighborSet a).ncard = 2 := by
  rw [M.neighbours, Set.ncard_pair (M.sep a)]

theorem regular [M.graph.LocallyFinite] : M.graph.IsRegularOfDegree 2 := by
  intro a
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact M.degree_two a

theorem cycles : M.graph.IsCycles := fun a _ => M.degree_two a

def Closed (U : Set W) : Prop := ∀ a ∈ U, M.f a ∈ U ∧ M.g a ∈ U

theorem closed_iff_adj :
    M.Closed U ↔ ∀ ⦃a b⦄, a ∈ U → M.graph.Adj a b → b ∈ U := by
  constructor
  · intro h a b ha hab
    rcases hab with rfl | rfl
    · exact (h a ha).1
    · exact (h a ha).2
  · intro h a ha
    exact ⟨h ha (M.left_adj a),h ha (M.right_adj a)⟩

theorem closed_reachable (h : M.Closed U) (hx : x ∈ U)
    (hr : M.graph.Reachable x y) : y ∈ U := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact hx
  | cons hadj _ ih => exact ih ((M.closed_iff_adj.mp h) hx hadj)

/-- Membership is constant along a connected component. -/
theorem closed_iff_components :
    M.Closed U ↔ ∀ a ∈ U, (M.graph.connectedComponentMk a).supp ⊆ U := by
  constructor
  · intro h a ha b hb
    exact M.closed_reachable h ha (ConnectedComponent.exact
      (((M.graph.connectedComponentMk a).mem_supp_iff b).mp hb).symm)
  · intro h
    apply M.closed_iff_adj.mpr
    intro a b ha hab
    exact h a ha ((ConnectedComponent.mem_supp_iff _ _).mpr
      (ConnectedComponent.sound hab.reachable.symm))

theorem closed_iff_union :
    M.Closed U ↔ ∃ I : Set M.graph.ConnectedComponent, U = ⋃ c ∈ I, c.supp := by
  refine ⟨fun h => ⟨{c | c.supp ⊆ U}, ?_⟩, ?_⟩
  · ext a
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
    exact ⟨fun ha => ⟨_, M.closed_iff_components.mp h a ha, rfl⟩,
      fun ⟨_,hs,ha⟩ => hs ha⟩
  · rintro ⟨I,rfl⟩
    apply M.closed_iff_adj.mpr
    intro a b ha hab
    simp only [Set.mem_iUnion] at ha ⊢
    obtain ⟨c,hc,ha⟩ := ha
    exact ⟨c,hc,c.mem_supp_of_adj_mem_supp ha hab⟩

theorem component_closed (c : M.graph.ConnectedComponent) : M.Closed c.supp :=
  M.closed_iff_adj.mpr fun _ _ => c.mem_supp_of_adj_mem_supp

theorem closed_compl (h : M.Closed U) : M.Closed Uᶜ :=
  M.closed_iff_adj.mpr fun _ _ ha hab hb => ha ((M.closed_iff_adj.mp h) hb hab.symm)

/-- Restrict a colour to a closed subset. -/
def colour (f : W → W) (hi : Function.Involutive f)
    (hadj : ∀ a, M.graph.Adj a (f a)) (hc : ∀ a ∈ U, f a ∈ U) : M.graph.Subgraph where
  verts := U
  Adj a b := a ∈ U ∧ f a = b
  adj_sub := by rintro a _ ⟨_,rfl⟩; exact hadj a
  edge_vert := fun h => h.1
  symm := ⟨by rintro a _ ⟨ha,rfl⟩; exact ⟨hc _ ha,hi a⟩⟩

theorem colour_matching (f : W → W) (hi : Function.Involutive f)
    (hadj : ∀ a, M.graph.Adj a (f a)) (hc : ∀ a ∈ U, f a ∈ U) :
    (M.colour f hi hadj hc).IsMatching :=
  fun a ha => ⟨f a,⟨ha,rfl⟩,fun _ h => h.2.symm⟩

theorem closed_even [Finite W] (h : M.Closed U) : Even U.ncard := by
  let := Fintype.ofFinite W
  have hm := M.colour_matching M.f M.fi M.left_adj (U := U) (fun a ha => (h a ha).1)
  rw [Set.ncard_eq_toFinset_card']
  exact hm.even_card

theorem closed_large [Finite W] (h : M.Closed U) (hu : U.Nonempty) : 4 ≤ U.ncard := by
  obtain ⟨a,ha⟩ := hu
  have hs : ({a,M.f a,M.g a} : Set W) ⊆ U := by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨ha,h a ha⟩
  have hc := Set.ncard_le_ncard hs
  rw [Set.ncard_insert_of_notMem (by simp [(M.fn a).symm,(M.gn a).symm]),
    Set.ncard_pair (M.sep a)] at hc
  have he := Nat.even_iff.mp (M.closed_even h)
  omega

end MatchingPair

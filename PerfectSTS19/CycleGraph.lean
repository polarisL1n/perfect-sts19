import PerfectSTS19.Matching
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Perfect pairs and closed sets

On two disjoint matchings a Hamiltonian cycle exhausts *all* edges. Each
connected component of a finite union is itself a cycle of even order at least
four. The small-set criterion below is specialized only at the final step.
-/

open SimpleGraph
open scoped Classical

universe u

namespace MatchingPair

variable {W : Type u} (M : MatchingPair W)

/-- A literal spanning simple cycle in the graph. -/
def SingleCycle [DecidableEq W] : Prop :=
  ∃ a : W, ∃ p : M.graph.Walk a a, p.IsHamiltonianCycle

/-- No nonempty proper closed subset of size at most half the vertex set. -/
def NoSmallClosed : Prop :=
  ∀ U : Set W, M.Closed U → U.Nonempty → Nat.card W < 2 * U.ncard

/-- The finite list of forbidden closed sizes for a graph on sixteen points. -/
def Barrier : Prop :=
  ∀ U : Set W, M.Closed U → U.ncard ≠ 4 ∧ U.ncard ≠ 6 ∧ U.ncard ≠ 8

theorem support_size {G : SimpleGraph W} {a : W} {p : G.Walk a a}
    (hp : p.IsCycle) : p.toSubgraph.verts.ncard = p.length := by
  have he : p.toSubgraph.verts = (p.support.tail.toFinset : Set W) := by
    ext x
    rw [p.mem_verts_toSubgraph, Finset.mem_coe, List.mem_toFinset,
      ← p.support_tail_of_not_nil hp.not_nil]
    constructor
    · intro hx
      rw [← Walk.cons_support_tail hp.not_nil, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact p.tail.end_mem_support
      · exact hx
    · intro hx
      rw [← Walk.cons_support_tail hp.not_nil]
      exact List.mem_cons_of_mem _ hx
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup,
    List.length_tail, Walk.length_support, Nat.add_sub_cancel]

theorem component_cycle [Finite W] (c : M.graph.ConnectedComponent) :
    ∃ a : W, ∃ p : M.graph.Walk a a, p.IsCycle ∧ p.toSubgraph.verts = c.supp ∧
      p.length = c.supp.ncard ∧ Even p.length ∧ 4 ≤ p.length := by
  obtain ⟨a,ha⟩ := c.nonempty_supp
  obtain ⟨p,hp,hc⟩ := M.cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    ha ⟨_,M.left_adj a⟩
  have he : p.length = c.supp.ncard := by rw [← hc,support_size hp]
  refine ⟨a,p,hp,hc,he,?_⟩
  rw [he]
  exact ⟨M.closed_even (M.component_closed c),
    M.closed_large (M.component_closed c) c.nonempty_supp⟩

theorem singleCycle_iff_connected [DecidableEq W] [Finite W] : M.SingleCycle ↔ M.graph.Connected := by
  constructor
  · rintro ⟨a,p,hp⟩
    have : Nonempty W := ⟨a⟩
    exact ⟨fun x y => Walk.reachable_of_mem_support (hp.mem_support x) (hp.mem_support y)⟩
  · intro h
    obtain ⟨a⟩ := h.nonempty
    obtain ⟨v,p,hp,hc,_⟩ := M.component_cycle (M.graph.connectedComponentMk a)
    refine ⟨v,p,Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hp,?_⟩⟩
    intro b
    rw [← p.mem_verts_toSubgraph,hc,ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.sound (h.preconnected b a)

/-- This rules out the ambiguity between a spanning cycle and an entire graph
that is a cycle. The cycle subgraph and the original graph have identical adjacency. -/
theorem hamiltonian_all_edges [DecidableEq W] [Finite W] {a : W} {p : M.graph.Walk a a}
    (hp : p.IsHamiltonianCycle) (x y : W) : p.toSubgraph.Adj x y ↔ M.graph.Adj x y := by
  let := Fintype.ofFinite W
  exact hp.isCycle.adj_toSubgraph_iff_of_isCycles M.cycles
    ((p.mem_verts_toSubgraph).mpr (hp.mem_support x)) y

theorem connected_iff_noSmallClosed [Finite W] [Nonempty W] :
    M.graph.Connected ↔ M.NoSmallClosed := by
  constructor
  · intro h U hu hne
    obtain ⟨a,ha⟩ := hne
    have he : U = Set.univ := Set.eq_univ_of_forall
      fun b => M.closed_reachable hu ha (h.preconnected a b)
    rw [he,Set.ncard_univ]
    have hpos : 0 < Nat.card W := Nat.card_pos_iff.mpr ⟨inferInstance,inferInstance⟩
    omega
  · intro h
    refine ⟨?_⟩
    intro a b
    by_contra hnot
    let c := M.graph.connectedComponentMk a
    have hb : b ∈ c.suppᶜ := fun h' =>
      hnot (ConnectedComponent.exact ((c.mem_supp_iff b).mp h').symm)
    have hc := M.component_closed c
    have h₁ := h _ hc c.nonempty_supp
    have h₂ := h _ (M.closed_compl hc) ⟨b,hb⟩
    have hadd := Set.ncard_add_ncard_compl c.supp
    omega

theorem noSmallClosed_iff_barrier (h16 : Nat.card W = 16) :
    M.NoSmallClosed ↔ M.Barrier := by
  let := Nat.finite_of_card_ne_zero (show Nat.card W ≠ 0 by omega)
  constructor
  · intro h U hu
    by_cases hn : U.Nonempty
    · have := h U hu hn
      omega
    · rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.ncard_empty]
      decide
  · intro h U hu hn
    have hbound := M.closed_large hu hn
    have hev := Nat.even_iff.mp (M.closed_even hu)
    obtain ⟨h₄,h₆,h₈⟩ := h U hu
    omega

theorem connected_iff_barrier (h16 : Nat.card W = 16) :
    M.graph.Connected ↔ M.Barrier := by
  obtain ⟨hn,hf⟩ := Nat.card_pos_iff.mp (show 0 < Nat.card W by omega)
  exact M.connected_iff_noSmallClosed.trans (M.noSmallClosed_iff_barrier h16)

theorem singleCycle_iff_barrier [DecidableEq W] (h16 : Nat.card W = 16) :
    M.SingleCycle ↔ M.Barrier := by
  let := Nat.finite_of_card_ne_zero (show Nat.card W ≠ 0 by omega)
  exact M.singleCycle_iff_connected.trans (M.connected_iff_barrier h16)

theorem singleCycle_iff_sixteen [DecidableEq W] (h16 : Nat.card W = 16) :
    M.SingleCycle ↔ ∃ a : W, ∃ p : M.graph.Walk a a, p.IsCycle ∧ p.length = 16 := by
  simp only [SingleCycle, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq_natCard, h16]

end MatchingPair

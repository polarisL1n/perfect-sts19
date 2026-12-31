import PerfectSTS19.Basic
import PerfectSTS19.CycleGraph

/-!
# The standard perfect Steiner triple system condition

The residual vertex set excludes all three points of the distinguished block.
The edge characterization uses the original family of blocks directly. A
perfect system has a Hamiltonian cycle for every pair, equivalently its entire
pair graph is the cycle (see `cycle_uses_every_edge`).
-/

open SimpleGraph
open scoped Classical

universe u

namespace SteinerTripleSystem

variable {V : Type u} (S : SteinerTripleSystem V) {x y : V}

/-- The points off the block through x,y. -/
noncomputable def outside (x y : V) : Set V := ({x,y,S.third x y} : Set V)ᶜ

theorem mem_outside {p : V} :
    p ∈ S.outside x y ↔ p ≠ x ∧ p ≠ y ∧ p ≠ S.third x y := by
  simp [outside]

theorem outside_symm (x y : V) : S.outside x y = S.outside y x := by
  unfold outside
  rw [S.third_comm x y, Set.insert_comm]

theorem outside_card [Finite V] (h : x ≠ y) :
    Nat.card (S.outside x y) = Nat.card V - 3 := by
  obtain ⟨hx,hy,_⟩ := S.third_spec h
  have hs := Set.ncard_compl_add_ncard ({x,y,S.third x y} : Set V)
  rw [Set.ncard_insert_of_notMem (by simp [h,hx.symm]), Set.ncard_pair hy.symm] at hs
  rw [Nat.card_coe_set_eq, outside]
  omega

theorem left_mem (_h : x ≠ y) {p : V} (hp : p ∈ S.outside x y) :
    S.third x p ∈ S.outside x y := by
  obtain ⟨hx,hy,hz⟩ := S.mem_outside.mp hp
  refine S.mem_outside.mpr ⟨(S.third_spec hx.symm).1,?_,?_⟩
  · intro he
    exact hz ((S.third_inv x p).symm.trans (congrArg (S.third x) he))
  · intro he
    exact hy ((S.third_inv x p).symm.trans ((congrArg (S.third x) he).trans (S.third_inv x y)))

theorem right_mem (h : x ≠ y) {p : V} (hp : p ∈ S.outside x y) :
    S.third y p ∈ S.outside x y := by
  rw [S.outside_symm] at hp ⊢
  exact S.left_mem h.symm hp

/-- The links of the two distinguished points on the remaining vertices. -/
noncomputable def links (h : x ≠ y) : MatchingPair (S.outside x y) where
  f p := ⟨S.third x p.val,S.left_mem h p.property⟩
  g p := ⟨S.third y p.val,S.right_mem h p.property⟩
  fi p := Subtype.ext (S.third_inv x p.val)
  gi p := Subtype.ext (S.third_inv y p.val)
  fn p := fun e => (S.third_spec (S.mem_outside.mp p.property).1.symm).2.1
    (congrArg Subtype.val e)
  gn p := fun e => (S.third_spec (S.mem_outside.mp p.property).2.1.symm).2.1
    (congrArg Subtype.val e)
  sep p := by
    intro he
    have hv : S.third x p.val = S.third y p.val := congrArg Subtype.val he
    rw [S.third_comm x, S.third_comm y] at hv
    exact h ((S.third_inv p.val x).symm.trans
      ((congrArg (S.third p.val) hv).trans (S.third_inv p.val y)))

/-- The simple cycle graph of a pair of distinct points. -/
noncomputable def cycleGraph (h : x ≠ y) : SimpleGraph (S.outside x y) :=
  (S.links h).graph

/-- Block-based adjacency, independent of the representation by operations. -/
theorem adj_iff_blocks (h : x ≠ y) (a b : S.outside x y) :
    (S.cycleGraph h).Adj a b ↔
      ({x,a.val,b.val} : Finset V) ∈ S.blocks ∨ ({y,a.val,b.val} : Finset V) ∈ S.blocks := by
  obtain ⟨hx,hy,_⟩ := S.mem_outside.mp a.property
  rw [S.block_iff hx.symm, S.block_iff hy.symm]
  exact or_congr Subtype.ext_iff Subtype.ext_iff

/-- An explicit single-cycle condition for each pair, in Mathlib's graph API. -/
def Perfect : Prop :=
  ∀ x y : V, ∀ h : x ≠ y, ∃ a : S.outside x y,
    ∃ p : (S.cycleGraph h).Walk a a, p.IsHamiltonianCycle

/-- Record the multiset of component orders, retaining repetitions. -/
noncomputable def cycleType [Finite V] (h : x ≠ y) : Multiset ℕ :=
  let := Fintype.ofFinite (S.cycleGraph h).ConnectedComponent
  Finset.univ.val.map (fun c : (S.cycleGraph h).ConnectedComponent => c.supp.ncard)

theorem cycle_uses_every_edge [Finite V] (h : x ≠ y) {a : S.outside x y}
    {p : (S.cycleGraph h).Walk a a} (hp : p.IsHamiltonianCycle) (u v : S.outside x y) :
    p.toSubgraph.Adj u v ↔ (S.cycleGraph h).Adj u v :=
  (S.links h).hamiltonian_all_edges hp u v

theorem perfect_iff_connected [Finite V] :
    S.Perfect ↔ ∀ x y : V, ∀ h : x ≠ y, (S.cycleGraph h).Connected :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h =>
    (S.links h).singleCycle_iff_connected

theorem perfect_iff_sixteen (h19 : Nat.card V = 19) :
    S.Perfect ↔ ∀ x y : V, ∀ h : x ≠ y, ∃ a : S.outside x y,
      ∃ p : (S.cycleGraph h).Walk a a, p.IsCycle ∧ p.length = 16 := by
  have := Nat.finite_of_card_ne_zero (show Nat.card V ≠ 0 by omega)
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h =>
    (S.links h).singleCycle_iff_sixteen (by rw [S.outside_card h,h19])

theorem perfect_iff_barrier (h19 : Nat.card V = 19) :
    S.Perfect ↔ ∀ x y : V, ∀ h : x ≠ y, (S.links h).Barrier := by
  have := Nat.finite_of_card_ne_zero (show Nat.card V ≠ 0 by omega)
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h =>
    (S.links h).singleCycle_iff_barrier (by rw [S.outside_card h,h19])

end SteinerTripleSystem

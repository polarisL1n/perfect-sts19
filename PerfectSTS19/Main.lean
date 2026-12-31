import PerfectSTS19.Equivalence
import PerfectSTS19.Internal

/-!
# Nonexistence of a perfect Steiner triple system of order 19

The statement refers only to unordered three-point blocks and Hamiltonian
cycles of their two-link graphs. The imported internal result is used here,
after the entire representation equivalence has already been proved.
-/

universe u

/-- No perfect Steiner triple system exists on any type of cardinality 19. -/
theorem no_perfect_steiner_triple_system_of_card_19
    (V : Type u) (h : Nat.card V = 19) :
    ¬ ∃ S : SteinerTripleSystem V, S.Perfect := by
  rintro ⟨S,hS⟩
  obtain ⟨D,_,_,_,hD⟩ := (S.perfect_iff_representable h).mp hS
  exact Sts19.noPerfectSTS19 D hD

/-- The order-19 theorem, in terms of the standard block and graph definitions. -/
theorem no_perfect_steiner_triple_system_19 :
    ¬ ∃ S : SteinerTripleSystem (Fin 19), S.Perfect :=
  no_perfect_steiner_triple_system_of_card_19 (Fin 19) (by simp)

/-- Every STS(19) has some pair whose cycle graph has more than one component. -/
theorem exists_disconnected_pair_of_card_19 {V : Type u} (h : Nat.card V = 19)
    (S : SteinerTripleSystem V) :
    ∃ x y : V, ∃ hxy : x ≠ y, ¬ (S.cycleGraph hxy).Connected := by
  have := Nat.finite_of_card_ne_zero (show Nat.card V ≠ 0 by omega)
  by_contra! hall
  exact no_perfect_steiner_triple_system_of_card_19 V h
    ⟨S,S.perfect_iff_connected.mpr hall⟩

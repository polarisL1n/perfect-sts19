import PerfectSTS19.Perfect

/-!
The types expected by the external statement audit. This module imports
no representation, search engine, design problem or exclusion result.
These are propositions. No inhabitant is postulated or used as a proof.
-/

namespace Reference

universe u

def standard : Prop :=
  ¬ ∃ S : SteinerTripleSystem (Fin 19), S.Perfect

def universal : Prop :=
  ∀ (V : Type u), Nat.card V = 19 → ¬ ∃ S : SteinerTripleSystem V, S.Perfect

/-- Negative control. A change of order must be detected. -/
def altered : Prop :=
  ¬ ∃ S : SteinerTripleSystem (Fin 21), S.Perfect

end Reference

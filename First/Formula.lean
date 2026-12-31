import First.Triples
import First.Multiplicity

/-!
# The exact number of possible first exterior blocks

Counts are of unordered triples on the fixed vertex set. Pentagons are
rooted at either end of their uniquely coloured edge and traversed with
that edge last. Hexagons have equal colours on opposite edges and are
rooted and directed. No claim is made that a locally legal block extends
to a whole perfect system.
-/

namespace Seed.Triple

universe u
variable {X : Type u} {S : Triple X}

def allowed (S : Triple X) : Set (Set X) :=
  {T | T.ncard = 3 ∧ S.Free T ∧ S.Extend T}

theorem all_candidates (S : Triple X) [Finite X] :
    S.allowed.ncard + S.failures.ncard = S.independent.ncard := by
  have eq : S.independent \ S.failures = S.allowed := by
    ext T
    simp only [independent,failures,allowed,Set.mem_sdiff,Set.mem_ofPred_eq]
    tauto
  have ss : S.failures ⊆ S.independent := fun _ h => ⟨h.1,h.2.1⟩
  rw [← eq,Set.ncard_sdiff_add_ncard_of_subset ss]

/-- Natural-number version avoiding a negative polynomial at eight. -/
theorem extension_formula (hm : 8 ≤ Nat.card X) (h : S.NoShort) :
    6*S.allowed.ncard + 18*Nat.card X =
      Nat.card X*((Nat.card X-4)*(Nat.card X-8)+6) +
      6*S.Pentagons.ncard + 2*S.Hexagons.ncard := by
  have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by omega)
  have p := all_candidates S
  have q := independent_count hm (triangle_free hm h)
  have r := failure_count hm h
  omega

/-- With undirected cycle counts p and r the correction is 2p + 4r. -/
theorem extension_count (hm : 10 ≤ Nat.card X) (h : S.NoShort) :
    6*S.allowed.ncard = Nat.card X*(Nat.card X-2)*(Nat.card X-10) +
        6*S.Pentagons.ncard + 2*S.Hexagons.ncard := by
  have e := extension_formula (by omega) h
  have calc₁ : (Nat.card X-4)*(Nat.card X-8)+6 = (Nat.card X-2)*(Nat.card X-10)+18 := by
    generalize he : Nat.card X = m at *
    obtain ⟨q,rfl⟩ : ∃ q, m = 10+q := ⟨m-10,by omega⟩
    rw [show 10+q-4=6+q by omega,show 10+q-8=2+q by omega,
      show 10+q-2=8+q by omega,show 10+q-10=q by omega]
    ring
  rw [calc₁,Nat.mul_add,← Nat.mul_assoc] at e
  omega

theorem extension_count_16 (hm : Nat.card X = 16) (h : S.NoShort) :
    3*S.allowed.ncard = 672 + 3*S.Pentagons.ncard + S.Hexagons.ncard := by
  have e := extension_count (by omega) h
  rw [hm] at e
  omega

end Seed.Triple

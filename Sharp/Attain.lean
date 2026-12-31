import Sharp.Finite

/-!
# A finite list of all possible pairs of counts
-/

namespace Seed.Triple

/-- One unrooted seed realizes all twelve patterns. The allowed point p
may depend on the pattern. In joint m the same p works for every pattern. -/
def full (m : ℕ) : Prop :=
  ∃ (X : Type) (S : Triple X), Nat.card X = m ∧ S.NoShort ∧
    ∀ s d, rangeSD s d → ∃ p, S.exhibits p s d

theorem joint_full {m : ℕ} (h : joint m) : full m := by
  obtain ⟨X,S,p,n,a,b⟩ := h
  exact ⟨X,S,n,a,fun s d r => ⟨p,b s d r⟩⟩

theorem full_each {m s d : ℕ} (h : full m) (r : rangeSD s d) : realizes m s d := by
  obtain ⟨X,S,n,a,b⟩ := h
  obtain ⟨p,u⟩ := b s d r
  exact ⟨X,S,p,n,a,u⟩

namespace Demo

theorem dozen (P : ℕ → ℕ → Prop)
    (h0 : P 0 8)
    (h1 : P 0 9)
    (h2 : P 0 10)
    (h3 : P 0 11)
    (h4 : P 1 7)
    (h5 : P 1 8)
    (h6 : P 1 9)
    (h7 : P 1 10)
    (h8 : P 1 11)
    (h9 : P 2 8)
    (h10 : P 2 9)
    (h11 : P 2 10) :
    ∀ s d, rangeSD s d → P s d := by
  intro s d h
  rcases h with (⟨rfl,a,b⟩|⟨rfl,a,b⟩|⟨rfl,a,b⟩)
  · have t : d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
    rcases t with (rfl|rfl|rfl|rfl) <;> assumption
  · have t : d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
    rcases t with (rfl|rfl|rfl|rfl|rfl) <;> assumption
  · have t : d = 8 ∨ d = 9 ∨ d = 10 := by omega
    rcases t with (rfl|rfl|rfl) <;> assumption

end Demo
end Seed.Triple

import PerfectSTS19.Code

/-!
# Unrestricted low-bit-first prefix codes

A competing code may assign an arbitrary word to a descent. We quantify
over the actual words as well as their lengths. In particular the slot
inequality need not be supplied by the user of the comparison theorem.
-/

open Finset

namespace Pricing

open Unbounded

universe u
variable {W : Type u}

/-- The last two clauses treat the two directions of prefix comparison
between a rejection and a descent, whose word is d of length b. -/
structure Instantaneous (L c : W → ℕ) (b d : ℕ) : Prop where
  lengths : ∀ w, 0 < L w
  length : 0 < b
  rangeR : ∀ w, c w < 2^(L w)
  rangeD : d < 2^b
  separate : ∀ i j, L i ≤ L j → c j % 2^(L i) = c i → i = j
  rd : ∀ w, L w ≤ b → d % 2^(L w) ≠ c w
  dr : ∀ w, b ≤ L w → c w % 2^b ≠ d

private theorem residue {v n x : ℕ} (hv : v < 2^n) (hx : x ∈ words v n) :
    x % 2^n = v := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

private theorem shared {v n w m x : ℕ} (hv : v < 2^n) (hw : w < 2^m) (h : n ≤ m)
    (hx : x ∈ words v n) (hy : x ∈ words w m) : w % 2^n = v := by
  rw [← residue hw hy, Nat.mod_mod_of_dvd x (pow_dvd_pow 2 h), residue hv hx]

theorem Instantaneous.capacity [DecidableEq W] [Fintype W] {L c : W → ℕ} {b d : ℕ}
    (a : Instantaneous L c b d) : Capacity L b := by
  refine Unbounded.kraft L c b d a.rangeR a.rangeD ?_ ?_
  · intro i j ne
    rw [disjoint_left]
    intro x hi hj
    rcases le_total (L i) (L j) with h|h
    · exact ne (a.separate i j h (shared (a.rangeR i) (a.rangeR j) h hi hj))
    · exact ne (a.separate j i h (shared (a.rangeR j) (a.rangeR i) h hj hi)).symm
  · intro w
    rw [disjoint_left]
    intro x hd hw
    rcases le_total b (L w) with h|h
    · exact a.dr w h (shared a.rangeD (a.rangeR w) h hd hw)
    · exact a.rd w h (shared (a.rangeR w) a.rangeD h hw hd)

namespace Code

theorem Prefix.instant {L c : Label → ℕ} (h : Prefix L c) :
    Instantaneous L c 2 0 := by
  refine ⟨fun w => lt_of_lt_of_le (by decide : 0 < 2) (h.1 w).1, by decide,
    fun w => (h.1 w).2.1, by decide, h.2, ?_, fun w _ => (h.1 w).2.2⟩
  intro w _
  rw [Nat.zero_mod]
  exact fun e => (h.1 w).2.2 (by rw [← e])

end Code
end Pricing

import PerfectSTS19.Pricing

/-!
# Optimal covers for a given profile of word lengths

A finite collection of sites has a choice of several labels per site.
If each lower level set of a proposed length assignment covers a maximum
number of sites for its cardinality, choosing a cheapest eligible label
is optimal against all assignments with the same length profile. Nothing
in this lemma assumes binary coding or a particular search problem.
-/

open Finset

namespace Pricing.Coverage

universe u v
variable {W : Type u} {R : Type v} [DecidableEq W] [DecidableEq R]
variable [Fintype W] [Fintype R]

def level (p : W → ℕ) (n : ℕ) : Finset W := univ.filter (fun w => p w ≤ n)

def MaximalLevels (A : W → Finset R) (p : W → ℕ) : Prop :=
  ∀ n : ℕ, ∀ U : Finset W, U.card = (level p n).card →
    (U.biUnion A).card ≤ ((level p n).biUnion A).card

theorem layer {m N : ℕ} (hm : m ≤ N) : m + ∑ n ∈ range N, lit m n = N := by
  have he : (range N).filter (fun n => m ≤ n) = range N \ range m := by
    ext i
    simp only [mem_filter,mem_sdiff,mem_range,not_lt]
  unfold lit
  rw [sum_boole, he, card_sdiff_of_subset (range_mono hm), card_range, card_range]
  simp only [Nat.cast_id]
  omega

omit [DecidableEq R] in
theorem layer_sum {N : ℕ} (p : R → ℕ) (small : ∀ r, p r ≤ N) :
    (∑ r, p r) + (∑ n ∈ range N, count p n) = Fintype.card R * N := by
  unfold count
  rw [sum_comm (s := range N), ← sum_add_distrib, sum_const_nat (m := N)
    (fun r _ => layer (small r)), card_univ]

omit [DecidableEq R] in
theorem of_count (p q : R → ℕ) (h : ∀ n, count q n ≤ count p n) :
    ∑ r, p r ≤ ∑ r, q r := by
  let N := (∑ r, p r) + ∑ r, q r
  have hp := layer_sum (N := N) p (fun r =>
    (single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_univ r)).trans (Nat.le_add_right _ _))
  have hq := layer_sum (N := N) q (fun r =>
    (single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_univ r)).trans (Nat.le_add_left _ _))
  have hs := sum_le_sum (s := range N) (fun n _ => h n)
  omega

omit [DecidableEq W] in
theorem optimal (A : W → Finset R) (p q : W → ℕ) (g f : R → W)
    (maximal : MaximalLevels A p)
    (same : ∀ n, (level q n).card = (level p n).card)
    (greedy : ∀ r w, r ∈ A w → p (g r) ≤ p w)
    (ok : ∀ r, r ∈ A (f r)) :
    ∑ r, p (g r) ≤ ∑ r, q (f r) := by
  apply of_count
  intro n
  rw [count_eq, count_eq]
  refine (card_le_card ?_).trans ((maximal n (level q n) (same n)).trans (card_le_card ?_))
  · intro r hr
    exact mem_biUnion.mpr ⟨f r,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2⟩,ok r⟩
  · intro r hr
    obtain ⟨w,hw,hwr⟩ := mem_biUnion.mp hr
    exact mem_filter.mpr ⟨mem_univ _,(greedy r w hwr).trans (mem_filter.mp hw).2⟩

end Pricing.Coverage

import Counted.HistogramFacts

/-!
# Sharp price bands for the seven-bit constraint

The price 44,250 per terminal slot separates every losing length profile
by at least 1,114 bits. The previous choice of 44,000 suffices for the
minimum only.
-/

namespace Counted.Small
open Pricing Pricing.Code Pricing.Short Pricing.Unbounded Pricing.Interval Finset

structure Bands {R : Type} [DecidableEq R] (A : Label → Finset R) : Prop where
  at3 : Band A 354000 0 ∅ 1114
  at4 : Band A 177000 35712 K 1114
  at5 : Band A 88500 618740 H 1114
  at6 : Band A 44250 1016990 H 1114
  top : (K.biUnion A).card = 566712
  second : (K'.biUnion A).card = 565598

variable {xs : List Site}

private theorem empty_gain {R : Type} [DecidableEq R] (A : Label → Finset R) (w : Label) :
    gain A ∅ w = (A w).card := by simp [gain]

set_option maxHeartbeats 1200000 in
theorem bands (len : xs.length = 2037386) (z : Totals (tally xs))
    (sm : hist xs = z64) : Bands (incidence xs) := by
  have h : xs.length < 4194304 := by omega
  have d := ledger len z
  have hh : H.card = 9 := by decide +kernel
  have score (n : Nat) :
      ((subset n).biUnion (incidence xs)).card = coverage z64 n := by
    rw [← coverage_eq xs h,sm]
  constructor
  · apply finish
    refine Interval.drop (V := ∅) (empty_subset _) ?_ (exact_set ?_)
    · intro w _ _
      rw [empty_gain]
      have := d.maximum w
      omega
    · simp
  · apply finish
    refine Interval.drop (V := F) (empty_subset _) ?_ ?_
    · intro w _ hw
      rw [empty_gain,← total xs h]
      have := z.inner w hw
      omega
    intro D _ hd
    have rep := (number_spec D).2.trans (inter_eq_left.mpr hd)
    have price := table.2.2 ⟨number D,(number_spec D).1⟩
    change coverage z64 (number D) + fine (subset (number D)) K 1114 ≤
        35712 + 177000 * (subset (number D)).card at price
    rw [← score,rep] at price
    exact price
  · apply finish
    refine Interval.drop (V := H) (empty_subset _) ?_ ?_
    · intro w _ hw
      rw [empty_gain]
      have := d.peripheral w hw
      omega
    refine fill (V := H) (Subset.refl _) ?_ (exact_set ?_)
    · intro w hw _
      rw [← restricted_total xs h w hw]
      have := z.central w hw
      omega
    · rw [d.middle,hh]
  · apply finish
    refine fill (V := H) (subset_univ _) ?_ ?_
    · intro w hw _
      have := d.centre w hw
      omega
    refine Interval.drop (V := H) (Subset.refl _) ?_ (exact_set ?_)
    · intro w _ hw
      have := d.extra w hw
      omega
    · rw [d.middle,hh]
  · exact (score 21).trans table.1
  · exact (score 37).trans table.2.1

end Counted.Small

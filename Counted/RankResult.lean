import Counted.RankProfile

/-!
# Simultaneous optimality and uniqueness for all length profiles

The three measurements are sufficient. There is no assumption on the
generator of the proposed order or on the maximum-coverage calculation.
-/

namespace Counted.Ranked
open Finset Pricing.Code

def BestCovers (xs : List Site) : Prop :=
  ∀ U : Finset Label, score (incidence xs) U ≤ score (incidence xs) (leading U.card)

def Maxima (xs : List Site) : Prop := Levels xs ∧ Tie xs

def OneOrder (xs : List Site) : Prop :=
  ∀ order : Label ≃ Label, Nested xs order ↔ order = perm

def OneAssignment (xs : List Site) : Prop :=
  ∃ f : Occ xs → Label, FirstChoice xs f ∧
    ∀ (order : Label ≃ Label) (g : Occ xs → Label),
      Dominant xs order g ↔ order = perm ∧ g = f

def AllProfiles (xs : List Site) : Prop :=
  ∃ f : Occ xs → Label, FirstChoice xs f ∧
    ∀ (order : Label ≃ Label) (g : Occ xs → Label),
      Universal xs order g ↔ order = perm ∧ g = f

structure Conclusions (b : Batch) : Prop where
  best : BestCovers b.trace.sites
  maxima : Maxima b.trace.sites
  order : OneOrder b.trace.sites
  masses : OneAssignment b.trace.sites
  prices : AllProfiles b.trace.sites

theorem classify {b : Batch} (q : Checked b 498 757602 757104 2037386 sum349)
    (bins : Small.Done b Small.z64) (data : Done b measured) : Conclusions b := by
  have len : b.trace.sites.length < 4194304 := by rw [q.sites]; decide
  have totals : Totals (tally b.trace.sites) := q.columns.symm ▸ sums
  have all := levels b.trace.sites len totals bins data
  have ties := ranked_tie b.trace.sites len data
  have valid := q.incidenceLedger.valid
  exact ⟨dominates all ties,⟨all,ties⟩,nested_unique all ties,
    unique_majorant all ties valid,unique_profile all ties valid⟩

end Counted.Ranked

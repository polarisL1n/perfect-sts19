import Counted.RankPrices

/-!
# The first four choices

A label outside the first six has raw incidence at most 134,498.
For these cardinalities that loss alone suffices. The existing 64 bins
compare all competing subsets of the leading six labels.
-/

namespace Counted.Ranked
open Finset Pricing.Code Pricing.Short

def leading (k : Nat) : Finset Label := (initial k).image perm

theorem leading_card (k : Nat) (hk : k ≤ 57) : (leading k).card = k := by
  rw [leading,card_image_of_injective _ perm.injective,initial_card k hk]

theorem rank_score (xs : List Site) (U : Finset Label) :
    score (byRank xs) U = score (incidence xs) (U.image perm) := by
  unfold score
  congr 1
  ext r
  simp [mem_biUnion,byRank]

def benchmark (k : Nat) := Small.coverage Small.z64 (Small.number (leading k))

set_option maxHeartbeats 5000000 in
theorem small_table :
    (∀ n : Fin 5, leading n.val ⊆ F ∧
       (0 < n.val → (n.val-1)*198363+134498 < benchmark n.val)) ∧
    (∀ i : Fin 64, let U := Small.subset i.val
      U.card < 5 → U = leading U.card ∨
      Small.coverage Small.z64 i.val < benchmark U.card) := by
  constructor <;> decide +kernel

theorem restricted (xs : List Site) (h : xs.length < 4194304) (z : Small.hist xs = Small.z64)
    (U : Finset Label) (hu : U ⊆ F) :
    score (incidence xs) U = Small.coverage Small.z64 (Small.number U) := by
  have e := (Small.number_spec U).2.trans (inter_eq_left.mpr hu)
  rw [← z,Small.coverage_eq xs h,e]
  rfl

theorem early_score (xs : List Site) (h : xs.length < 4194304) (z : Small.hist xs = Small.z64)
    (k : Nat) (hk : k < 5) : score (incidence xs) (leading k) = benchmark k :=
  restricted xs h z (leading k) (small_table.1 ⟨k,hk⟩).1

theorem early (xs : List Site) (h : xs.length < 4194304) (t : Totals (tally xs))
    (z : Small.hist xs = Small.z64) (U : Finset Label) (hk : U.card < 5) :
    U = leading U.card ∨ score (incidence xs) U < score (incidence xs) (leading U.card) := by
  rw [early_score xs h z _ hk]
  by_cases hs : U ⊆ F
  · have rep := (Small.number_spec U).2.trans (inter_eq_left.mpr hs)
    have test := small_table.2 ⟨Small.number U,(Small.number_spec U).1⟩
    rw [restricted xs h z U hs]
    dsimp only at test
    rw [rep] at test
    exact test hk
  right
  obtain ⟨w,hw,out⟩ := not_subset.mp hs
  have inside : (incidence xs w).card ≤ 134498 :=
    (total xs h w).symm.le.trans (t.inner w out)
  have cap (i : Label) : (incidence xs i).card ≤ 198363 :=
    (total xs h i).symm.le.trans (t.maximum i)
  have b := sum_le_sum (s := U.erase w) (fun i _ => cap i)
  rw [sum_const_nat (m := 198363) (fun _ _ => rfl),card_erase_of_mem hw] at b
  have e := add_sum_erase U (fun i => (incidence xs i).card) hw
  have l : score (incidence xs) U ≤ ∑ i ∈ U, (incidence xs i).card := card_biUnion_le
  have st : (U.card-1)*198363+134498 < benchmark U.card :=
    (small_table.1 ⟨U.card,hk⟩).2 (card_pos.mpr ⟨w,hw⟩)
  omega

end Counted.Ranked

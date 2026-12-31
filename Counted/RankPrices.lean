import Counted.RankNumbers

/-!
# Arithmetic verification for the 52 interior cardinalities

The four ranges bound peak memory during reduction. All reports use
the same proposed matrix, window lengths and thresholds.
-/

namespace Counted.Ranked
open Finset Pricing.Code

set_option maxHeartbeats 60000000 in
theorem checked5 : ∀ v : Fin 13, Good measured cutTable lowTable highTable (v.val + 5) := by
  decide +kernel

set_option maxHeartbeats 60000000 in
theorem checked18 : ∀ v : Fin 13, Good measured cutTable lowTable highTable (v.val + 18) := by
  decide +kernel

set_option maxHeartbeats 60000000 in
theorem checked31 : ∀ v : Fin 13, Good measured cutTable lowTable highTable (v.val + 31) := by
  decide +kernel

set_option maxHeartbeats 60000000 in
theorem checked44 : ∀ v : Fin 13, Good measured cutTable lowTable highTable (v.val + 44) := by
  decide +kernel

theorem checked (k : Nat) (hk : 5 ≤ k) (hi : k < 57) :
    Good measured cutTable lowTable highTable k := by
  by_cases h : k < 18
  · simpa only [Nat.sub_add_cancel hk] using checked5 ⟨k-5,by omega⟩
  by_cases h' : k < 31
  · simpa only [Nat.sub_add_cancel (Nat.le_of_not_lt h)] using checked18 ⟨k-18,by omega⟩
  by_cases h'' : k < 44
  · simpa only [Nat.sub_add_cancel (Nat.le_of_not_lt h')] using checked31 ⟨k-31,by omega⟩
  simpa only [Nat.sub_add_cancel (Nat.le_of_not_lt h'')] using checked44 ⟨k-44,by omega⟩

variable {xs : List Site} (h : xs.length < 4194304) (hz : matrix xs = measured)

include h hz

theorem middle (k : Nat) (hk : 5 ≤ k) (hi : k < 57)
    (U : Finset Label) (hc : U.card = k) :
    score (byRank xs) U ≤ score (byRank xs) (initial k) := by
  have pass := checked k hk hi
  exact (to_certificate h hz pass).optimal pass.1 U (hc.trans (initial_card k hi.le).symm)

theorem middle_unique (k : Nat) (hk : 5 ≤ k) (hi : k < 57) (ne : k ≠ 14)
    (U : Finset Label) (hc : U.card = k)
    (e : score (byRank xs) (initial k) ≤ score (byRank xs) U) :
    U = initial k := by
  have pass := checked k hk hi
  have lt := pass.2.1.resolve_left ne
  have est := (to_certificate h hz pass).bound U
  have eq := hc.trans (initial_card k hi.le).symm
  rw [card_sdiff_comm eq] at est
  by_cases hp : 0 < ((initial k) \ U).card
  · have := Nat.mul_lt_mul_of_pos_left lt hp
    omega
  have sub : initial k ⊆ U := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  exact (eq_of_subset_of_card_le sub eq.le).symm

end Counted.Ranked

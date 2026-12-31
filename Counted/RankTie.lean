import Counted.RankEarly

/-!
# The one exceptional size

At size fourteen only ranks 13 and 15 can participate in an exchange
without strictly decreasing the bound. The actual cover sizes of the two
sets are then obtained from the diagonal and one column.
-/

namespace Counted.Ranked
open Finset Pricing.Code

def alt : Finset Label := insert 15 (initial 13)

def fee (i : Label) := if i = 13 then 19552 else 19553
def room (j : Label) := if j = 15 then 19552 else 19551

set_option maxHeartbeats 3000000 in
theorem boundaries : ∀ i : Label,
    (i.val < 14 →
      fee i ≤ read22 measured 0 i.val ∨
      fee i + overlap measured cutTable 14 i.val ≤ entry measured i.val i.val) ∧
    (¬i.val < 14 → exposure measured cutTable 14 i.val ≤ room i) := by
  decide +kernel

theorem identify (U : Finset Label) (sz : U.card = 14)
    (e : ∑ i ∈ initial 14 \ U, fee i ≤ ∑ j ∈ U \ initial 14, room j) :
    U = initial 14 ∨ U = alt := by
  have cd := initial_card 14 (by decide)
  have eq := card_sdiff_comm (sz.trans cd.symm)
  have a (i : Label) : 19552 ≤ fee i := by unfold fee; split <;> decide
  have b (i : Label) : room i ≤ 19552 := by unfold room; split <;> decide
  have f := sum_le_sum (s := initial 14 \ U) (fun i _ => a i)
  have g := sum_le_sum (s := U \ initial 14) (fun i _ => b i)
  have c : (∑ _i ∈ initial 14 \ U, 19552 : ℕ) = ∑ _i ∈ U \ initial 14, 19552 := by
    rw [sum_const,sum_const,eq]
  have miss (i : Label) (hi : i ∈ initial 14 \ U) : i = 13 := by
    by_contra ne
    have ls : 19552 < fee i := by simp [fee,ne]
    have t := sum_lt_sum (s := initial 14 \ U) (fun j _ => a j) ⟨i,hi,ls⟩
    exact (not_le_of_gt t) ((e.trans g).trans c.ge)
  have add (i : Label) (hi : i ∈ U \ initial 14) : i = 15 := by
    by_contra ne
    have ls : room i < 19552 := by simp [room,ne]
    have t := sum_lt_sum (s := U \ initial 14) (fun j _ => b j) ⟨i,hi,ls⟩
    exact (not_le_of_gt t) ((c.ge.trans f).trans e)
  by_cases sub : U ⊆ initial 14
  · exact Or.inl (eq_of_subset_of_card_le sub (sz.trans cd.symm).ge)
  right
  obtain ⟨v,hv,hv'⟩ := not_subset.mp sub
  have av := add v (mem_sdiff.mpr ⟨hv,hv'⟩)
  have hns : ¬initial 14 ⊆ U := by
    intro s
    exact sub (eq_of_subset_of_card_le s (sz.trans cd.symm).le).ge
  obtain ⟨w,hw,hw'⟩ := not_subset.mp hns
  have mw := miss w (mem_sdiff.mpr ⟨hw,hw'⟩)
  subst v w
  ext i
  rw [alt,mem_insert,initial_mem]
  constructor
  · intro h
    by_cases p : i ∈ initial 14
    · have ne : i ≠ 13 := fun e => hw' (e ▸ h)
      rw [initial_mem] at p
      right
      have val : i.val ≠ 13 := fun a => ne (Fin.ext a)
      omega
    · exact Or.inl (add i (mem_sdiff.mpr ⟨h,p⟩))
  · rintro (rfl|h)
    · exact hv
    · by_contra n
      have hi := miss i (mem_sdiff.mpr ⟨(initial_mem _ _).mpr (by omega),n⟩)
      have val : i.val = 13 := congrArg Fin.val hi
      omega

theorem after_last {R : Type} [DecidableEq R] (A : Label → Finset R)
    (k : Nat) (j : Label) :
    score A (insert j (initial k)) =
      ∑ i, if i.val < k then cell A i i else cell A i j := by
  rw [score_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : i.val < k
  · rw [ite_eq_left h,full A _ i (mem_insert_of_mem ((initial_mem _ _).mpr h))]
  rw [ite_eq_right h]
  have e : row A i ∩ (insert j (initial k)).biUnion A = row A i ∩ A j := by
    ext r
    rw [mem_inter,mem_inter]
    apply and_congr_right
    intro x
    constructor
    · intro a
      obtain ⟨v,hv,b⟩ := mem_biUnion.mp a
      rcases mem_insert.mp hv with rfl|v'
      · exact b
      · rw [initial_mem] at v'
        exact False.elim (((row_mem A i r).mp x).2 v (show v.val < i.val from lt_of_lt_of_le v' (Nat.le_of_not_lt h)) b)
    · exact fun b => mem_biUnion.mpr ⟨j,mem_insert_self _ _,b⟩
  exact congrArg card e

def lastScore (z : Nat) (j : Label) :=
  ∑ i : Label, if i.val < 13 then entry z i.val i.val else entry z i.val j.val

theorem ties :
    initial 14 = insert 13 (initial 13) ∧ alt.card = 14 ∧ alt ≠ initial 14 ∧
    lastScore measured 13 = 1516654 ∧ lastScore measured 15 = 1516654 := by
  decide +kernel

variable {xs : List Site} (h : xs.length < 4194304) (hz : matrix xs = measured)
include h hz

theorem tie_exact :
    score (byRank xs) (initial 14) = 1516654 ∧ score (byRank xs) alt = 1516654 := by
  have e (j : Label) :
      score (byRank xs) (insert j (initial 13)) = lastScore measured j := by
    rw [← hz,after_last]
    simp only [lastScore,entry_eq h]
  rw [ties.1,alt,e,e]
  exact ties.2.2.2

theorem only_tie (U : Finset Label) (hc : U.card = 14)
    (he : score (byRank xs) (initial 14) ≤ score (byRank xs) U) :
    U = initial 14 ∨ U = alt := by
  have g := to_certificate h hz (checked 14 (by decide) (by decide))
  apply identify U hc
  have lo : ∀ i ∈ initial 14, fee i ≤ (single (byRank xs) i).card ∨
      fee i + ∑ j ∈ (windows cutTable 14 i).erase i, cell (byRank xs) i j ≤
        cell (byRank xs) i i := by
    intro i hi
    have b := (boundaries i).1 ((initial_mem _ _).mp hi)
    rw [← hz,read22_eq,Nat.mul_zero,Nat.zero_add,count_single xs h,overlap_eq h,entry_eq h] at b
    exact b
  have up : ∀ j ∉ initial 14,
      (∑ i, debit (byRank xs) (initial 14) (windows cutTable 14) i j) ≤ room j := by
    intro j hj
    rw [← exposure_eq h,hz]
    exact (boundaries j).2 (fun a => hj ((initial_mem _ _).mpr a))
  have := g.weighted U fee room lo up
  omega

end Counted.Ranked

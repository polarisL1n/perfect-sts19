import Counted.SmallScan
import Counted.Arithmetic

/-!
# A small additional census for the length-seven limit

At price 177,000 per label it will suffice to consider subsets of F.
An integer with 64 base-2^22 digits records how many occurrences have
each of the intersections with F. Bin zero is included.
-/

namespace Counted.Small
open Pricing.Code Pricing.Short Pricing.Unbounded Finset

def rank (w : Label) : Nat := if w.val < 19 then w.val - 16 else w.val - 32

def subset (n : Nat) := F.filter (fun w => n.testBit (rank w))

def number (D : Finset Label) := index
    (decide (16 ∈ D)) (decide (17 ∈ D)) (decide (18 ∈ D))
    (decide (35 ∈ D)) (decide (36 ∈ D)) (decide (37 ∈ D))

theorem flags : ∀ a b c d e f : Bool,
    let m := index a b c d e f
    m < 64 ∧ (16 ∈ subset m ↔ a) ∧ (17 ∈ subset m ↔ b) ∧
      (18 ∈ subset m ↔ c) ∧ (35 ∈ subset m ↔ d) ∧
      (36 ∈ subset m ↔ e) ∧ (37 ∈ subset m ↔ f) := by
  decide +kernel

theorem subset_prop (n : Nat) : subset n ⊆ F := filter_subset _ _

theorem number_spec (D : Finset Label) :
    number D < 64 ∧ subset (number D) = D ∩ F := by
  obtain ⟨h,h1,h2,h3,h4,h5,h6⟩ :=
    flags (decide (16 ∈ D)) (decide (17 ∈ D)) (decide (18 ∈ D))
      (decide (35 ∈ D)) (decide (36 ∈ D)) (decide (37 ∈ D))
  refine ⟨h,?_⟩
  ext w
  rw [mem_inter]
  by_cases hw : w ∈ F
  · rw [and_iff_left hw]
    simp only [F,mem_insert,mem_singleton] at hw
    simp only [decide_eq_true_eq] at h1 h2 h3 h4 h5 h6
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  · exact iff_of_false (fun e => hw (subset_prop _ e)) (fun e => hw e.2)

theorem pattern_eq (s : Site) : pattern s = number s.options := by
  have flag (w : Label) :
      decide (w ∈ s.options) = block s.board s.i s.j s.k w.val := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,options_iff]
    rfl
  unfold pattern number
  simp only [flag]
  rfl

theorem pattern_lt (s : Site) : pattern s < 64 := by
  rw [pattern_eq]
  exact (number_spec _).1

theorem packet_one (s : Site) :
    power (pattern s) = pack 64 (fun i => if pattern s = i then 1 else 0) := by
  simp [pack,ite_mul,mem_range,pattern_lt s]

variable (xs : List Site)

theorem hist_sum :
    hist xs = ∑ r : Occ xs, power (pattern (xs.get r)) := by
  induction xs with
  | nil =>
    change 0 = ∑ r : Fin 0, _
    simp
  | cons s xs ih =>
    change power (pattern s) + hist xs = ∑ r : Fin (xs.length+1), _
    rw [sum_positions,ih]
    rfl

def weight (s : Site) (i : Nat) : Nat := if pattern s = i then 1 else 0

theorem hist_pack :
    hist xs = pack 64 (fun i => ∑ r : Occ xs, weight (xs.get r) i) := by
  rw [hist_sum,← pack_sum univ (fun r : Occ xs => weight (xs.get r)) 64]
  exact sum_congr rfl fun r _ => packet_one _

theorem hist_column (h : xs.length < 4194304) (i : Fin 64) :
    column (hist xs) i.val = ∑ r : Occ xs, weight (xs.get r) i.val := by
  rw [hist_pack,column_pack _ _ _ _ i.isLt]
  intro j
  calc
    _ ≤ ∑ _ : Occ xs, 1 := sum_le_sum (fun r _ => by unfold weight; split <;> decide)
    _ = xs.length := by simp [Occ]
    _ < _ := h

def coverage (z k : Nat) : Nat :=
  ∑ i : Fin 64, column z i.val * hit (subset i.val) (subset k)

theorem weight_total (s : Site) (k : Nat) :
    (∑ i : Fin 64, weight s i.val * hit (subset i.val) (subset k)) =
      hit s.options (subset k) := by
  let j : Fin 64 := ⟨pattern s,pattern_lt s⟩
  have wt (i : Fin 64) : weight s i.val = if j = i then 1 else 0 := by
    simp only [weight,Fin.ext_iff,j]
  simp only [wt,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_eq_of_mem univ j (fun i => hit (subset i.val) (subset k)) (mem_univ _)]
  change hit (subset (pattern s)) (subset k) = _
  rw [pattern_eq,(number_spec _).2,hit,inter_assoc,inter_eq_right.mpr (subset_prop k)]
  rfl

theorem coverage_eq (h : xs.length < 4194304) (k : Nat) :
    coverage (hist xs) k = ((subset k).biUnion (incidence xs)).card := by
  simp only [coverage,hist_column xs h,Finset.sum_mul]
  rw [sum_comm]
  have e (V : Finset (Occ xs)) : V.card = ∑ r : Occ xs, if r ∈ V then 1 else 0 := by
    rw [←card_filter]
    simp
  rw [e]
  apply sum_congr rfl
  intro r _
  rw [weight_total]
  simp only [hit,Counted.mem_union,opts]
  split <;> simp_all

def z64 : Nat := 0xb00000000008000028001e2000000000010000080006400000800070000384019dc0000000000200000c00058000004000a600014c0163b00001c0006200019c0080a0002640106a004900285170000000000300001000078000008000550001c40166c000010000730002d80107a000154007cf004bfc2922c000024000b20001d800ef500017c010240020342810500079c017e5005a3428fc1005c34281670a9574eb1e0

def K := subset 21
def K' := subset 37

theorem leaders : K = {16,18,36} ∧ K' = {16,18,37} ∧ K ⊆ H ∧ K' ⊆ H := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem table :
    coverage z64 21 = 566712 ∧ coverage z64 37 = 565598 ∧
    ∀ k : Fin 64, coverage z64 k.val + fine (subset k.val) K 1114 ≤
        35712 + 177000 * (subset k.val).card := by
  decide +kernel

end Counted.Small

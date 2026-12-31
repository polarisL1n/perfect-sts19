import Counted.RankKeys

/-!
# Recovering the first-rank matrix from the carry-free sum
-/

namespace Counted.Ranked
open Finset Pricing.Code

def byRank (xs : List Site) (i : Label) := incidence xs (perm i)

theorem byRank_iff (xs : List Site) (i : Label) (r : Occ xs) :
    r ∈ byRank xs i ↔ i ∈ options (xs.get r) := by
  simp [byRank,mem_incidence,options,opts]

theorem tag_iff (xs : List Site) (i : Label) (r : Occ xs) :
    tag (xs.get r) = i.val+1 ↔ r ∈ row (byRank xs) i := by
  rw [tag,first_hit,and_iff_right i.isLt,row_mem,byRank_iff,mem_options]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · intro h j hj a
    exact h j.val hj ((mem_options _ _).mp ((byRank_iff _ _ _).mp a))
  · intro h j hj a
    let v : Label := ⟨j,lt_trans hj i.isLt⟩
    exact h v hj ((byRank_iff _ _ _).mpr ((mem_options _ _).mpr a))

theorem alone_single (xs : List Site) (i : Label) (r : Occ xs) :
    i ∈ alone (options (xs.get r)) ↔ r ∈ single (byRank xs) i := by
  rw [alone,mem_filter,← byRank_iff,single,mem_sdiff,mem_biUnion]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · rintro h ⟨v,hv,hr⟩
    exact (mem_erase.mp hv).1 (h v ((byRank_iff _ _ _).mp hr))
  · intro h v hv
    by_contra ne
    exact h ⟨v,mem_erase.mpr ⟨ne,mem_univ _⟩,(byRank_iff _ _ _).mpr hv⟩

theorem flatten (n : Nat) (g : Nat → Nat → Nat) :
    pack (57*n) (fun i => g (i/57) (i%57)) =
      ∑ i ∈ range n, pack 57 (g i) * power (57*i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [Nat.mul_succ,pack_split,ih,sum_range_succ]
    refine congrArg (fun x => _ + x * power (57*n)) ?_
    apply pack_congr
    intro i hi
    rw [show (57*n+i)/57 = n by omega,show (57*n+i)%57 = i by omega]

def descriptor (s : Site) (a j : Nat) : Nat :=
  (if a = 0 then (flagAt (alone (options s)) j).toNat else 0) +
  (if a = tag s then (flagAt (options s) j).toNat else 0)

def fieldAt (s : Site) (i : Nat) := descriptor s (i/57) (i%57)

theorem empty_options (s : Site) (h : tag s = 0) : options s = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  exact (first_zero _ _).mp h i.val i.isLt ((mem_options s i).mp hi)

theorem small (s : Site) (i : Nat) : fieldAt s i ≤ 1 := by
  by_cases h : tag s = 0
  · simp [fieldAt,descriptor,empty_options _ h,alone,flagAt]
  unfold fieldAt descriptor
  have le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  split <;> split <;> first | omega | simpa using le _

theorem one (s : Site) (a : Nat) :
    pack 57 (descriptor s a) =
      (if a = 0 then digits (alone (options s)) else 0) +
      (if a = tag s then digits (options s) else 0) := by
  simp only [pack,descriptor,add_mul,ite_mul,zero_mul,sum_add_distrib]
  rw [digits_pack,digits_pack]
  by_cases h : a = 0 <;> by_cases h' : a = tag s <;> simp [h,h',pack]

theorem packet_pack (s : Site) : packetAt s = pack (57*58) (fieldAt s) := by
  unfold fieldAt
  rw [packet_eq,flatten]
  simp only [one,add_mul,ite_mul,zero_mul,sum_add_distrib]
  rw [sum_ite_eq' _ 0,sum_ite_eq' _ (tag s)]
  simp [mem_range,tag_lt,power_eq]

variable (xs : List Site)

theorem matrix_sum : matrix xs = ∑ r : Occ xs, packetAt (xs.get r) := by
  induction xs with
  | nil =>
    change 0 = ∑ r : Fin 0, _
    simp
  | cons s xs ih =>
    change packetAt s + matrix xs = ∑ r : Fin (xs.length+1), _
    rw [sum_positions,ih]
    rfl

theorem matrix_pack :
    matrix xs = pack (57*58) (fun i => ∑ r : Occ xs, fieldAt (xs.get r) i) := by
  rw [matrix_sum,← pack_sum univ (fun r : Occ xs => fieldAt (xs.get r))]
  exact sum_congr rfl fun _ _ => packet_pack _

theorem matrix_column (h : xs.length < 4194304) (a : Nat) (ha : a < 58) (j : Label) :
    column (matrix xs) (57*a+j.val) =
      ∑ r : Occ xs, descriptor (xs.get r) a j.val := by
  have hj := j.isLt
  rw [matrix_pack,column_pack _ _ _ _ (by omega)]
  · simp only [fieldAt,show (57*a+j.val)/57 = a by omega,show (57*a+j.val)%57 = j.val by omega]
  · intro v
    calc
      _ ≤ ∑ _ : Occ xs, 1 := sum_le_sum (fun _ _ => small _ _)
      _ = xs.length := by simp [Occ]
      _ < _ := h

theorem one_indicator (D : Finset Label) (i : Label) :
    (flagAt D i.val).toNat = if i ∈ D then 1 else 0 := by
  have e (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  simp only [e,flagAt_val]

theorem count_single (h : xs.length < 4194304) (j : Label) :
    column (matrix xs) j.val = (single (byRank xs) j).card := by
  have e := matrix_column xs h 0 (by decide) j
  rw [Nat.mul_zero,Nat.zero_add] at e
  rw [e,← univ_inter (single (byRank xs) j),← filter_mem_eq_inter,card_filter]
  apply sum_congr rfl
  intro r _
  simp only [descriptor,ite_true,one_indicator,alone_single]
  by_cases z : 0 = tag (xs.get r)
  · rw [ite_eq_left z,empty_options _ z.symm]
    simp
  · rw [ite_eq_right z,add_zero]

theorem count_cell (h : xs.length < 4194304) (i j : Label) :
    column (matrix xs) (57*(i.val+1)+j.val) = cell (byRank xs) i j := by
  rw [matrix_column xs h _ (by omega),cell,← univ_inter (row _ i ∩ _),
    ← filter_mem_eq_inter,card_filter]
  apply sum_congr rfl
  intro r _
  simp only [descriptor,Nat.succ_ne_zero,ite_false,zero_add,one_indicator,mem_inter,
    byRank_iff,← tag_iff]
  by_cases e : i.val+1 = tag (xs.get r)
  · simp only [e,ite_true,true_and]
  · simp only [ite_eq_right e,Ne.symm e,false_and,ite_false]

end Counted.Ranked

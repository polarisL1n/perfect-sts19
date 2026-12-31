import Counted.RankFacts

/-!
# A small arithmetic check for a table of protection sets

The certificate for size k specifies two prices and a prefix length
for each row of a k-element prefix. The prices and lengths need not
be supplied by a trusted algorithm.
-/

namespace Counted.Ranked
open Finset Pricing.Code

def initial (k : Nat) := univ.filter fun i : Label => i.val < k

theorem initial_mem (k : Nat) (i : Label) : i ∈ initial k ↔ i.val < k := by
  simp [initial]

theorem initial_card (k : Nat) (hk : k ≤ 57) : (initial k).card = k := by
  rw [initial,card_filter,Fin.sum_univ_eq_sum_range (fun i => if i < k then 1 else 0)]
  have e : (range 57).filter (fun i => i < k) = range k := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [← card_filter,e,card_range]

def read22 (z a j : Nat) : Nat :=
  Nat.land (Nat.shiftRight z (22*(57*a+j))) 4194303

theorem read22_eq (z a j : Nat) : read22 z a j = column z (57*a+j) := by
  change (z >>> (22*(57*a+j))) &&& (2^22-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,column,power_eq]

def entry (z i j : Nat) := read22 z (i+1) j

def low (l k : Nat) : Nat := Nat.land (Nat.shiftRight l (18*k)) 262143

def edge (d k i : Nat) : Nat :=
  Nat.max k (Nat.land (Nat.shiftRight d (6*(57*k+i))) 63)

def windows (d k : Nat) (i : Label) := initial (edge d k i.val)

def totalUpTo (n : Nat) (f : Nat → Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i a => Nat.add a (f i)) n

theorem total_range (n : Nat) (f : Nat → Nat) :
    totalUpTo n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => exact (sum_range_zero _).symm
  | succ n ih =>
    change totalUpTo n f + f n = _
    rw [ih,sum_range_succ]

theorem total_eq (f : Nat → Nat) : totalUpTo 57 f = ∑ i : Label, f i.val :=
  (total_range 57 f).trans (Fin.sum_univ_eq_sum_range f 57).symm

def overlap (z d k i : Nat) : Nat := totalUpTo 57 fun j =>
  if j ≠ i ∧ j < edge d k i then entry z i j else 0

def exposure (z d k j : Nat) : Nat := totalUpTo 57 fun i =>
  if i < k ∧ j < edge d k i then 0 else entry z i j

abbrev Good (z d l u k : Nat) : Prop :=
  low u k ≤ low l k ∧ (k = 14 ∨ low u k < low l k) ∧
  ∀ i : Label,
    (i.val < k →
       low l k ≤ read22 z 0 i.val ∨
       low l k + overlap z d k i.val ≤ entry z i.val i.val) ∧
    (¬ i.val < k → exposure z d k i.val ≤ low u k)

variable {xs : List Site} (h : xs.length < 4194304)

include h

theorem entry_eq (i j : Label) :
    entry (matrix xs) i.val j.val = cell (byRank xs) i j := by
  rw [entry,read22_eq,count_cell xs h]

theorem overlap_eq (d k : Nat) (i : Label) :
    overlap (matrix xs) d k i.val =
      ∑ j ∈ (windows d k i).erase i, cell (byRank xs) i j := by
  have e : (windows d k i).erase i =
      univ.filter (fun j : Label => j.val ≠ i.val ∧ j.val < edge d k i.val) := by
    ext j
    simp only [windows,mem_erase,initial_mem,mem_filter,mem_univ,true_and,ne_eq,Fin.ext_iff]
  rw [overlap,total_eq,e,sum_filter]
  simp only [entry_eq h]

theorem exposure_eq (d k : Nat) (j : Label) :
    exposure (matrix xs) d k j.val =
      ∑ i, debit (byRank xs) (initial k) (windows d k) i j := by
  rw [exposure,total_eq]
  simp only [entry_eq h,debit,initial_mem,windows]

theorem to_certificate {z d l u k : Nat} (hz : matrix xs = z) (passed : Good z d l u k) :
    Certificate (byRank xs) (initial k) (windows d k) (low l k) (low u k) := by
  subst z
  constructor
  · intro i _ j hj
    rw [windows,initial_mem,edge]
    exact lt_of_lt_of_le ((initial_mem _ _).mp hj) (Nat.le_max_left _ _)
  · intro i hi
    have b := (passed.2.2 i).1 ((initial_mem _ _).mp hi)
    rw [read22_eq,Nat.mul_zero,Nat.zero_add,count_single xs h,overlap_eq h,entry_eq h] at b
    exact b
  · intro j hj
    rw [← exposure_eq h]
    exact (passed.2.2 j).2 (fun a => hj ((initial_mem _ _).mpr a))

end Counted.Ranked

import Counted.RankScan
import Counted.RankBound

/-!
# First-hit labels and tagged masks

All ranks in this file start at zero. A row tag is one plus the first
rank, reserving zero for a site without a legal label.
-/

namespace Counted.Ranked
open Finset Pricing.Code

def rankOf (w : Nat) :=
  Nat.land (Nat.shiftRight
    0x61c82d35d660c2923c945539440d0c11626e07a685f92896eb77c358c2100b38cf4db2c6fae7a6a69d65c
    (Nat.mul 6 w)) 63

theorem inverse_table : ∀ i : Fin 57,
    label i.val < 57 ∧ rankOf i.val < 57 ∧
    rankOf (label i.val) = i.val ∧ label (rankOf i.val) = i.val := by
  decide +kernel

def perm : Fin 57 ≃ Label where
  toFun i := ⟨label i.val,(inverse_table i).1⟩
  invFun w := ⟨rankOf w.val,(inverse_table w).2.1⟩
  left_inv i := Fin.ext (inverse_table i).2.2.1
  right_inv w := Fin.ext (inverse_table w).2.2.2

def options (s : Site) : Finset Label := univ.filter (fun i => perm i ∈ s.options)

theorem mem_options (s : Site) (i : Label) :
    i ∈ options s ↔ eligible s i.val = true := by
  simp only [options,mem_filter,mem_univ,true_and,options_iff]
  rfl

theorem mask_eq (s : Site) : spread (eligible s) 57 = digits (options s) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [spread_bit,bits]
  constructor
  · rintro ⟨j,h,e,hj⟩
    exact ⟨⟨j,h⟩,(mem_options s ⟨j,h⟩).mpr hj,e⟩
  · rintro ⟨w,h,e⟩
    exact ⟨w.val,w.isLt,e,(mem_options _ _).mp h⟩

def first (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if first p n = 0 ∧ p n = true then n+1 else first p n

variable (p : Nat → Bool)

theorem first_le (n : Nat) : first p n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [first]; split <;> omega

theorem first_zero (n : Nat) : first p n = 0 ↔ ∀ i < n, p i ≠ true := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    rw [first]
    split
    next h =>
      simp only [Nat.succ_ne_zero,false_iff]
      exact fun a => a n (by omega) h.2
    next h =>
      rw [ih]
      constructor
      · intro a i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
        · exact a i hlt
        · exact fun b => h ⟨ih.mpr a,b⟩
      · exact fun a i hi => a i (by omega)

theorem first_hit (n i : Nat) :
    first p n = i+1 ↔ i < n ∧ p i = true ∧ ∀ j < i, p j ≠ true := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    rw [first]
    split
    next h =>
      have ha := (first_zero p n).mp h.1
      constructor
      · intro e
        have : n = i := by omega
        subst i
        exact ⟨by omega,h.2,ha⟩
      · rintro ⟨hi,b,_⟩
        have : ¬i<n := fun e => ha i e b
        omega
    next h =>
      rw [ih]
      constructor
      · exact fun ⟨a,b,c⟩ => ⟨by omega,b,c⟩
      · rintro ⟨a,b,c⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with e|rfl
        · exact ⟨e,b,c⟩
        · exact False.elim (h ⟨(first_zero p _).mpr c,b⟩)

theorem spread_zero (n : Nat) (h : first p n = 0) : spread p n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  simp only [spread_bit,Nat.zero_testBit,Bool.false_eq_true,iff_false]
  rintro ⟨i,hi,_,a⟩
  exact (first_zero p n).mp h i hi a

theorem tagged_eq (n : Nat) : tagged p n = 64 * spread p n + first p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (bif p n then
      let h := bif tagged p n == 0 then n+1 else 0
      tagged p n + h + (1 <<< (6+22*n)) else tagged p n) = _
    have val : (1 <<< (6+22*n)) = 64 * power n := by
      rw [Nat.shiftLeft_eq,one_mul,pow_add,power_eq]
      rfl
    have z : tagged p n = 0 ↔ first p n = 0 := by
      rw [ih]
      exact ⟨fun _ => by omega,fun e => by rw [spread_zero p n e,e]⟩
    rw [spread_succ,first]
    simp only [cond_eq_ite,beq_iff_eq,z,val]
    simp only [ih]
    by_cases h : p n = true
    · simp only [h,ite_true,and_true,Nat.mul_add]
      split <;> omega
    · simp [h]

def tag (s : Site) := first (eligible s) 57

theorem tag_lt (s : Site) : tag s < 58 := Nat.lt_succ_of_le (first_le _ _)

theorem packet_eq (s : Site) :
    packetAt s =
      digits (alone (options s)) + digits (options s) * power (57 * tag s) := by
  have lt : tag s < 64 := lt_trans (tag_lt s) (by decide)
  have e : tagged (eligible s) 57 = 64 * digits (options s) + tag s := by
    rw [tagged_eq,mask_eq]
    rfl
  have low : tagged (eligible s) 57 &&& 63 = tag s := by
    rw [e,Nat.and_two_pow_sub_one_eq_mod (n := 6)]
    change (64 * digits (options s) + tag s) % 64 = _
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  have high : tagged (eligible s) 57 >>> 6 = digits (options s) := by
    rw [e,Nat.shiftRight_eq_div_pow,Nat.mul_add_div (show 0 < 64 by decide),
      Nat.div_eq_of_lt lt,Nat.add_zero]
  change unique (tagged (eligible s) 57 >>> 6) +
    ((tagged (eligible s) 57 >>> 6) <<< (1254 * (tagged (eligible s) 57 &&& 63))) = _
  rw [low,high,digits_unique,Nat.shiftLeft_eq,power_eq,← Nat.mul_assoc 22 57 (tag s)]

end Counted.Ranked

import Counted.Scan
import PerfectSTS19.Short

/-!
# From bit masks to sets of witnesses

One isolated bit every 22 bits represents a subset of the 57 labels.
The spacing anticipates sums of at most 2,037,386 such contributions.
The semantic predicate below is the original short-walk test.
-/

namespace Counted
open Pricing.Code Pricing.Short Finset

def Site.options (s : Site) : Finset Label :=
  univ.filter fun w => Sts19.block s.board s.i s.j s.k w.val

theorem options_iff (s : Site) (w : Label) :
    w ∈ s.options ↔ Sts19.block s.board s.i s.j s.k w.val = true := by
  simp [Site.options]

theorem power_eq (n : Nat) : power n = 2 ^ (22*n) := by
  change 1 <<< (22*n) = _
  rw [Nat.shiftLeft_eq,one_mul]

theorem power_succ (n : Nat) : power (n+1) = power n * 4194304 := by
  rw [power_eq,power_eq,Nat.mul_succ,pow_add]
  rfl

theorem spread_succ (f : Nat → Bool) (n : Nat) :
    spread f (n+1) = if f n then spread f n + power n else spread f n := by
  change (bif f n then spread f n + power n else spread f n) = _
  rw [cond_eq_ite]

theorem spread_bound (f : Nat → Bool) (n : Nat) :
    spread f n < power n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [spread_succ,power_succ]
    split <;> omega

theorem spread_bit (f : Nat → Bool) (n i : Nat) :
    (spread f n).testBit i = true ↔ ∃ j < n, 22*j = i ∧ f j = true := by
  induction n with
  | zero =>
    change (0 : Nat).testBit i = true ↔ _
    simp
  | succ n ih =>
    rw [spread_succ]
    have h : spread f n < 2^(22*n) := power_eq n ▸ spread_bound f n
    by_cases hfn : f n = true
    · rw [ite_eq_left hfn,power_eq,← Nat.or_two_pow_eq_add_of_lt h,Nat.testBit_or,
        Bool.or_eq_true,ih,Nat.testBit_two_pow,decide_eq_true_eq]
      refine ⟨?_,?_⟩
      · rintro (⟨j,hj,hji,hfj⟩|hni)
        · exact ⟨j,Nat.lt_succ_of_lt hj,hji,hfj⟩
        · exact ⟨n,Nat.lt_succ_self n,hni,hfn⟩
      · rintro ⟨j,hj,hji,hfj⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|rfl
        · exact Or.inl ⟨j,hlt,hji,hfj⟩
        · exact Or.inr hji
    · rw [ite_eq_right hfn,ih]
      refine ⟨?_,?_⟩
      · rintro ⟨j,hj,hji,hfj⟩
        exact ⟨j,Nat.lt_succ_of_lt hj,hji,hfj⟩
      · rintro ⟨j,hj,hji,hfj⟩
        exact ⟨j,by have : j ≠ n := fun e => hfn (e ▸ hfj); omega,hji,hfj⟩

def flagAt (D : Finset Label) (i : Nat) : Bool :=
  if h : i < 57 then decide (⟨i,h⟩ ∈ D) else false

def digits (D : Finset Label) := spread (flagAt D) 57

theorem flagAt_val (D : Finset Label) (w : Label) : flagAt D w.val = true ↔ w ∈ D := by
  simp [flagAt,w.isLt]

theorem bits (D : Finset Label) (k : Nat) :
    (digits D).testBit k = true ↔ ∃ w ∈ D, 22*w.val = k := by
  rw [digits,spread_bit]
  constructor
  · rintro ⟨i,h,e,hf⟩
    exact ⟨⟨i,h⟩,(flagAt_val D ⟨i,h⟩).mp hf,e⟩
  · rintro ⟨w,hw,e⟩
    exact ⟨w.val,w.isLt,e,(flagAt_val D w).mpr hw⟩

theorem digits_mem (D : Finset Label) (w : Label) :
    (digits D).testBit (22*w.val) = true ↔ w ∈ D := by
  rw [bits]
  constructor
  · rintro ⟨v,hv,h⟩
    exact (show v = w from Fin.ext (by omega)) ▸ hv
  · exact fun hw => ⟨w,hw,rfl⟩

theorem digits_zero (D : Finset Label) : digits D = 0 ↔ D = ∅ := by
  constructor
  · intro h
    apply eq_empty_of_forall_notMem
    intro w hw
    have := (digits_mem D w).mpr hw
    simp [h] at this
  · rintro rfl
    apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    simp [bits]

theorem digits_and (D E : Finset Label) :
    digits D &&& digits E = digits (D ∩ E) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,bits,mem_inter]
  constructor
  · rintro ⟨⟨u,hu,eu⟩,v,hv,ev⟩
    have : v = u := Fin.ext (by omega)
    subst v
    exact ⟨u,⟨hu,hv⟩,eu⟩
  · rintro ⟨u,⟨hu,hv⟩,eu⟩
    exact ⟨⟨u,hu,eu⟩,u,hv,eu⟩

theorem digits_singleton (w : Label) : digits {w} = 2^(22*w.val) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [bits,Nat.testBit_two_pow]

def alone (D : Finset Label) := D.filter fun w => ∀ v ∈ D, v = w

theorem alone_iff (D : Finset Label) (w : Label) :
    w ∈ alone D ↔ D = {w} := by
  rw [alone,mem_filter]
  constructor
  · rintro ⟨hw,h⟩
    exact eq_singleton_iff_unique_mem.mpr ⟨hw,h⟩
  · rintro rfl
    simp

theorem digits_unique (D : Finset Label) :
    unique (digits D) = digits (alone D) := by
  by_cases he : D = ∅
  · subst D
    simp [unique,alone,(digits_zero ∅).mpr rfl]
  have hn : digits D ≠ 0 := mt (digits_zero D).mp he
  change (bif digits D &&& (digits D - 1) == 0 then digits D else 0) = _
  simp only [cond_eq_ite,beq_iff_eq,Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn]
  split
  next hp =>
    obtain ⟨k,hk⟩ := hp
    obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr he
    have only (v : Label) (hv : v ∈ D) : v = w := by
      have a := (digits_mem D v).mpr hv
      have b := (digits_mem D w).mpr hw
      simp only [hk,Nat.testBit_two_pow,decide_eq_true_eq] at a b
      exact Fin.ext (by omega)
    have : D = {w} := eq_singleton_iff_unique_mem.mpr ⟨hw,only⟩
    rw [this]
    apply congrArg digits
    ext v
    rw [alone_iff,mem_singleton,singleton_inj,eq_comm]
  next hp =>
    symm
    apply (digits_zero _).mpr
    apply eq_empty_of_forall_notMem
    intro w hw
    apply hp
    rw [(alone_iff _ _).mp hw,digits_singleton]
    exact ⟨_,rfl⟩

def miss (D E : Finset Label) := if D ∩ E = ∅ then D else ∅

theorem digits_miss (D E : Finset Label) :
    onMiss (digits D) (digits E) = digits (miss D E) := by
  change (bif digits D &&& digits E == 0 then digits D else 0) = _
  simp only [cond_eq_ite,beq_iff_eq,digits_and,digits_zero,miss]
  split
  · rfl
  · exact ((digits_zero _).mpr rfl).symm

theorem digits_site (s : Site) : sparse s.board s.i s.j s.k = digits s.options := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [sparse,spread_bit,bits]
  constructor
  · rintro ⟨j,h,e,hj⟩
    exact ⟨⟨j,h⟩,(options_iff s ⟨j,h⟩).mpr hj,e⟩
  · rintro ⟨w,h,e⟩
    exact ⟨w.val,w.isLt,e,(options_iff _ _).mp h⟩

set_option maxHeartbeats 1000000 in
theorem constants : fmask = digits F ∧ nmask = digits nextG ∧
    gmask = digits G ∧ jmask = digits J ∧ hmask = digits H ∧ tmask = digits T := by
  decide +kernel

end Counted

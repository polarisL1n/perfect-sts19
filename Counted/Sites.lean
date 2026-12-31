import Counted.Digits
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting occurrences of legal witnesses

An index is a rejection occurrence, so equal boards or equal sets of
options at different places contribute separately. This is exactly
the incidence relation used by the pricing theorem.
-/

namespace Counted
open Finset Pricing.Code Pricing.Short Pricing.Unbounded Pricing.Interval

abbrev Occ (xs : List Site) := Fin xs.length

def opts (xs : List Site) (r : Occ xs) := (xs.get r).options

def incidence (xs : List Site) (w : Label) : Finset (Occ xs) :=
  univ.filter fun r => w ∈ opts xs r

variable (xs : List Site)

theorem mem_incidence (w : Label) (r : Occ xs) :
    r ∈ incidence xs w ↔ w ∈ opts xs r := by simp [incidence]

theorem mem_union (U : Finset Label) (r : Occ xs) :
    r ∈ U.biUnion (incidence xs) ↔ (opts xs r ∩ U) ≠ ∅ := by
  rw [mem_biUnion, ← nonempty_iff_ne_empty]
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨w,mem_inter.mpr ⟨(mem_incidence _ _ _).mp h,hw⟩⟩
  · rintro ⟨w,hw⟩
    exact ⟨w,(mem_inter.mp hw).2,(mem_incidence _ _ _).mpr (mem_inter.mp hw).1⟩

theorem sum_positions {n : Nat} (f : Fin (n+1) → Nat) :
    (∑ i, f i) = f 0 + ∑ i : Fin n, f i.succ := by
  rw [Finset.sum_fin_eq_sum_range,Finset.sum_range_succ',Finset.sum_fin_eq_sum_range,
    Nat.add_comm (f 0)]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    simp only [dite_eq_left (Nat.succ_lt_succ h),dite_eq_left h]
    rfl

theorem tally_sum : tally xs = ∑ r : Occ xs, (xs.get r).contribution := by
  induction xs with
  | nil =>
    change 0 = ∑ r : Fin 0, _
    simp
  | cons s xs ih =>
    change s.contribution + tally xs = ∑ r : Fin (xs.length+1), _
    rw [sum_positions,ih]
    rfl

theorem tally_pack : tally xs = pack 349 (fun i => ∑ r : Occ xs, field (opts xs r) i) := by
  rw [tally_sum, ← pack_sum univ (fun r : Occ xs => field (opts xs r)) 349]
  exact sum_congr rfl fun r _ => contribution_eq (xs.get r)

variable (h : xs.length < 4194304)
include h

theorem tally_column (i : Nat) (hi : i < 349) :
    column (tally xs) i = ∑ r : Occ xs, field (opts xs r) i := by
  rw [tally_pack,column_pack _ _ _ _ hi]
  intro j
  calc
    _ ≤ ∑ _ : Occ xs, 1 := Finset.sum_le_sum (fun r _ => small (opts xs r) j)
    _ = xs.length := by simp [Occ]
    _ < _ := h

theorem vector_total (k : Nat) (hk : k < 6) (w : Label) :
    column (tally xs) (57*k+w.val) =
      (univ.filter (fun r : Occ xs => w ∈ vector (opts xs r) k)).card := by
  rw [tally_column _ h _ (by have := w.isLt; unfold Label at *; omega),card_filter]
  apply sum_congr rfl
  intro r _
  rw [field_vector _ _ _ hk w.isLt]
  simp only [← flagAt_val]
  cases flagAt _ _ <;> decide

theorem total (w : Label) :
    column (tally xs) w.val = (incidence xs w).card := by
  simpa only [Nat.mul_zero,zero_add,vector,incidence] using vector_total xs h 0 (by decide) w

theorem forced_total (w : Label) :
    column (tally xs) (57+w.val) = (forced (incidence xs) w).card := by
  rw [vector_total xs h 1 (by decide)]
  apply congrArg Finset.card
  ext r
  simp [vector,alone,forced,mem_incidence]

theorem restricted_total (w : Label) (hw : w ∈ H) :
    column (tally xs) (114+w.val) = gain (incidence xs) (H.erase w) w := by
  rw [show 114 = 57*2 from rfl,vector_total xs h _ (by decide)]
  unfold gain
  apply congrArg Finset.card
  ext r
  simp only [mem_filter,mem_univ,true_and,vector,alone,mem_inter,mem_sdiff,
    mem_biUnion,mem_erase,mem_incidence]
  constructor
  · rintro ⟨⟨ha,_⟩,ha'⟩
    refine ⟨ha,?_⟩
    rintro ⟨v,⟨hne,hv⟩,hv'⟩
    exact hne (ha' v ⟨hv',hv⟩)
  · rintro ⟨ha,ha'⟩
    refine ⟨⟨ha,hw⟩,?_⟩
    rintro v ⟨hv',hv⟩
    exact Classical.byContradiction fun hne => ha' ⟨v,⟨hne,hv⟩,hv'⟩

theorem gain_total (U : Finset Label) (k : Nat) (hk : k < 6)
    (v : ∀ D, vector D k = miss D U) (w : Label) :
    column (tally xs) (57*k+w.val) = gain (incidence xs) U w := by
  rw [vector_total xs h _ hk]
  unfold gain
  apply congrArg Finset.card
  ext r
  simp only [mem_filter,mem_univ,true_and,mem_sdiff,mem_incidence,mem_union,
    not_not,v,miss]
  split <;> simp_all

theorem hits_total (U : Finset Label) (k : Nat) (hk : k < 6)
    (v : ∀ D, scalar D k = hit D U) :
    column (tally xs) (342+k) = (U.biUnion (incidence xs)).card := by
  rw [tally_column _ h _ (by omega)]
  have e (V : Finset (Occ xs)) : V.card = ∑ r : Occ xs, if r ∈ V then 1 else 0 := by
    rw [←card_filter]
    simp
  rw [e]
  apply sum_congr rfl
  intro r _
  simp only [field_scalar,v,hit,mem_union]
  split <;> simp_all

theorem nonempty_total :
    column (tally xs) 348 =
      (univ.filter (fun r : Occ xs => opts xs r ≠ ∅)).card := by
  rw [tally_column _ h _ (by decide),card_filter]
  apply sum_congr rfl
  intro r _
  rw [show 348 = 342+6 from rfl,field_scalar,scalar]
  split <;> simp_all

end Counted

import Counted.Masks

/-!
# Carry-free summation

Base 2^22 is larger than the entire list. A sum of its site packets
can therefore be decoded column by column. The proofs here use the
actual precision and arbitrary lists, including lists with repetitions.
-/

namespace Counted

open Finset Pricing.Code Pricing.Short

def pack (k : Nat) (f : Nat → Nat) := ∑ i ∈ range k, f i * power i

def column (n i : Nat) := n / power i % 4194304

theorem pack_succ (k : Nat) (f : Nat → Nat) :
    pack (k+1) f = pack k f + f k * power k := sum_range_succ _ _

theorem power_add (k j : Nat) : power (k+j) = power j * power k := by
  rw [power_eq,power_eq,power_eq,Nat.mul_add,pow_add,Nat.mul_comm (2^_)]

theorem pack_split (k j : Nat) (f : Nat → Nat) :
    pack (k+j) f = pack k f + pack j (fun i => f (k+i)) * power k := by
  unfold pack
  rw [sum_range_add,Finset.sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [power_add,Nat.mul_assoc]

theorem pack_bound (k : Nat) (f : Nat → Nat) (h : ∀ i, f i < 4194304) :
    pack k f < power k := by
  induction k with
  | zero =>
    rw [pack,sum_range_zero]
    exact Nat.zero_lt_one
  | succ k ih =>
    have e := Nat.mul_le_mul_right (power k) (h k)
    rw [Nat.succ_mul,Nat.mul_comm 4194304] at e
    rw [pack_succ,power_succ]
    omega

theorem column_pack (k i : Nat) (f : Nat → Nat) (h : ∀ j, f j < 4194304) (hi : i < k) :
    column (pack k f) i = f i := by
  let l := k - (i+1)
  let t := pack l (fun j => f (i+1+j))
  have hp := pack_bound i f h
  have he : pack k f = pack i f + (f i + t * 4194304) * power i := by
    conv => lhs; rw [show k = i+1+l by omega,pack_split,pack_succ,power_succ]
    rw [Nat.add_mul,Nat.add_assoc,Nat.mul_assoc t,Nat.mul_comm 4194304]
  rw [column,he,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hp,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (h i)]

theorem pack_congr {f g : Nat → Nat} (k : Nat) (h : ∀ i < k, f i = g i) :
    pack k f = pack k g := by
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_range.mp hi)]

theorem pack_sum {α : Type} (S : Finset α) (f : α → Nat → Nat) (k : Nat) :
    (∑ a ∈ S, pack k (f a)) = pack k (fun i => ∑ a ∈ S, f a i) := by
  unfold pack
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

theorem spread_pack (p : Nat → Bool) (n : Nat) :
    spread p n = pack n (fun i => (p i).toNat) := by
  induction n with
  | zero => exact (sum_range_zero _).symm
  | succ n ih =>
    rw [spread_succ,pack_succ,ih]
    cases p n <;> simp

theorem digits_pack (D : Finset Label) :
    digits D = pack 57 (fun i => (flagAt D i).toNat) := spread_pack _ _

/-- Six vectors of 57 indicators and seven scalar indicators. -/
def vector (D : Finset Label) : Nat → Finset Label
  | 0 => D
  | 1 => alone D
  | 2 => alone (D ∩ H)
  | 3 => miss D H
  | 4 => miss D T
  | 5 => miss D F
  | _ => ∅

def hit (D U : Finset Label) : Nat := if D ∩ U = ∅ then 0 else 1

def scalar (D : Finset Label) : Nat → Nat
  | 0 => hit D F
  | 1 => hit D nextG
  | 2 => hit D G
  | 3 => hit D J
  | 4 => hit D H
  | 5 => hit D T
  | 6 => if D = ∅ then 0 else 1
  | _ => 0

def field (D : Finset Label) (i : Nat) : Nat :=
  if i < 342 then (flagAt (vector D (i/57)) (i%57)).toNat else scalar D (i-342)

theorem field_vector (D : Finset Label) (k j : Nat) (hk : k < 6) (hj : j < 57) :
    field D (57*k+j) = (flagAt (vector D k) j).toNat := by
  have a : (57*k+j)/57 = k := by omega
  have b : (57*k+j)%57 = j := by omega
  rw [field,ite_eq_left (by omega),a,b]

theorem field_scalar (D : Finset Label) (k : Nat) :
    field D (342+k) = scalar D k := by
  rw [field,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem small (D : Finset Label) (i : Nat) : field D i ≤ 1 := by
  unfold field
  split
  · cases flagAt _ _ <;> decide
  · generalize i-342 = k
    unfold scalar
    split <;> first | exact Nat.zero_le _ | unfold hit; split <;> decide | split <;> decide

theorem pack_next (D : Finset Label) (k : Nat) (hk : k < 6) :
    pack (57*k+57) (field D) = pack (57*k) (field D) +
        (digits (vector D k) <<< (22*(57*k))) := by
  rw [pack_split,digits_pack,Nat.shiftLeft_eq,← power_eq]
  have e : pack 57 (fun i => field D (57*k+i)) =
      pack 57 (fun i => (flagAt (vector D k) i).toNat) :=
    pack_congr _ (fun i hi => field_vector _ _ _ hk hi)
  rw [e]

theorem pack_vectors (D : Finset Label) :
    pack 342 (field D) = digits D + (digits (alone D) <<< 1254) +
      (digits (alone (D ∩ H)) <<< 2508) + (digits (miss D H) <<< 3762) +
      (digits (miss D T) <<< 5016) + (digits (miss D F) <<< 6270) := by
  have step (k : Nat) (hk : k < 6) := pack_next D k hk
  have first : pack 57 (field D) = digits D := by
    rw [digits_pack]
    apply pack_congr
    intro i hi
    simpa only [Nat.mul_zero,zero_add,vector] using field_vector D 0 i (by decide) hi
  have next (k : Nat) (hk : k < 6) (n m q : Nat) (e : 57*k+57=n)
      (u : 57*k=m) (v : 22*(57*k)=q) :
      pack n (field D) = pack m (field D) + (digits (vector D k) <<< q) := by
    rw [← e,← u,← v,step k hk]
  rw [next 5 (by decide) 342 285 6270 rfl rfl rfl,next 4 (by decide) 285 228 5016 rfl rfl rfl,
    next 3 (by decide) 228 171 3762 rfl rfl rfl,next 2 (by decide) 171 114 2508 rfl rfl rfl,
    next 1 (by decide) 114 57 1254 rfl rfl rfl,first]
  rfl

theorem bit_eq (D U : Finset Label) (i : Nat) :
    bit (digits D) (digits U) i = hit D U * power i := by
  change (bif digits D &&& digits U == 0 then 0 else power i) = _
  simp only [cond_eq_ite,beq_iff_eq,digits_and,digits_zero,hit]
  split <;> simp

theorem packet_eq (D : Finset Label) : packet (digits D) = pack 349 (field D) := by
  obtain ⟨hf,hn,hg,hj,hh,ht⟩ := constants
  have e (i : Nat) :
      pack (342+i+1) (field D) = pack (342+i) (field D) + scalar D i * power (342+i) := by
    rw [pack_succ,field_scalar]
  have last : (bif Nat.beq (digits D) 0 then 0 else power 348) = scalar D 6 * power 348 := by
    change (bif digits D == 0 then 0 else power 348) = _
    simp only [cond_eq_ite,beq_iff_eq,digits_zero,scalar]
    split <;> simp
  change _ = pack (342+6+1) (field D)
  rw [e 6,e 5,e 4,e 3,e 2,e 1,e 0]
  change _ = pack 342 (field D) + _ + _ + _ + _ + _ + _ + _
  rw [pack_vectors,packet,hf,hn,hg,hj,hh,ht,digits_unique,digits_and,digits_unique,
    digits_miss,digits_miss,digits_miss,bit_eq,bit_eq,bit_eq,bit_eq,bit_eq,bit_eq,last]
  rfl

theorem contribution_eq (s : Site) :
    s.contribution = pack 349 (field s.options) := by
  rw [Site.contribution,digits_site,packet_eq]

end Counted

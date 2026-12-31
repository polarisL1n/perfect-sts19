import Counted.SevenBands
import Counted.Optimal

/-!
# The seven-bit cap and its exact next cost

Lengths have to change at one of the thresholds 3, 4, 5 or 6 unless
there is a change in descent length. The four bands charge at least
1,114 for every changed threshold. Interchanging the words of 36
and 37 attains that difference.
-/

namespace Counted.Small
open Pricing Pricing.Code Pricing.Short Pricing.Unbounded Finset

def lengths (D : Finset Label) (w : Label) := if w ∈ D then 4 else if w ∈ H then 5 else 7

def words7 (w : Label) : Nat :=
  match w.val with
  | 16 => 1
  | 17 => 10
  | 18 => 3
  | 35 => 9
  | 36 => 2
  | 37 => 11
  | 54 => 25
  | 55 => 26
  | 56 => 27
  | i => if i < 16 then 5+8*i else if i < 35 then 6+8*(i-19) else 7+8*(i-38)

def swap (i : Label) : Label := if i = 36 then 37 else if i = 37 then 36 else i

set_option maxHeartbeats 2000000 in
theorem code7 : Prefix (lengths K) words7 := by
  unfold Prefix
  decide +kernel

theorem other7 : Prefix (lengths K') (words7 ∘ swap) ∧ lengths K' ≠ lengths K := by
  have invol : ∀ w, swap (swap w) = w := by decide +kernel
  have eq : lengths K' = lengths K ∘ swap := by
    funext w
    exact (by decide +kernel : ∀ i, lengths K' i = (lengths K ∘ swap) i) w
  constructor
  · rw [eq]
    refine ⟨fun w => code7.1 (swap w), ?_⟩
    intro i j h e
    have he := code7.2 (swap i) (swap j) h e
    exact (invol i).symm.trans ((congrArg swap he).trans (invol j))
  · intro h
    exact (by decide +kernel : lengths K' 36 ≠ lengths K 36) (congrFun h 36)

theorem within (D : Finset Label) (w : Label) : lengths D w ≤ 7 := by
  unfold lengths
  split <;> first | decide | split <;> decide

/-- All relevant continuations of the four or more low bits, in the
lookup table used by the seven-bit decoder. -/
theorem compact_table : ∀ w : Label, ∀ t : Fin 8,
    let data := words7 w + t.val * 2^(lengths K w)
    Sts19.compactDecoder.descend data = false ∧
    Nat.land (Sts19.Compact.entry data) 511 = w.val + 64*lengths K w := by
  decide +kernel

theorem compact_down : ∀ t : Fin 32,
    Sts19.compactDecoder.descend (4*t.val) = true ∧
    Sts19.compactDecoder.afterDescend (4*t.val) = t.val := by
  decide +kernel

theorem slots7 {L c : Label → Nat} {b z : Nat}
    (code : Instantaneous L c b z) (h : ∀ w, L w ≤ 7) (hb : b ≤ 7) :
    Slots L b := by
  have cap := code.capacity
  have one {k : Nat} (h : k ≤ 7) : slots k = 8 * 2^(7-k) := by
    interval_cases k <;> decide
  have many : ∑ w, slots (L w) = 8 * ∑ w, 2^(7-L w) := by
    rw [mul_sum]
    exact sum_congr rfl (fun w _ => one (h w))
  rw [Capacity,one hb,many] at cap
  unfold Slots
  omega

theorem priced_branch {b : Nat} (hb : 0 < b) (h : b ≤ 7) :
    2930208 + fine b 2 1114 ≤ 757104*b + 44250*2^(7-b) := by
  interval_cases b <;> decide

private theorem equality {X : Type} [DecidableEq X] {x y : X}
    (h : fine x y 1114 < 1114) : x = y := by
  unfold fine at h
  split at h <;> omega

theorem lock (L : Label → Nat) (h : ∀ w, L w ≤ 7)
    (a : tier L 3 = ∅) (b : tier L 4 = K) (c : tier L 5 = H) (d : tier L 6 = H) :
    L = lengths K := by
  funext w
  have lo : 3 < L w := by
    by_contra e
    have hm := (member L 3 w).mpr (le_of_not_gt e)
    simp [a] at hm
  have hk : w ∈ K ↔ L w ≤ 4 := b ▸ member L 4 w
  have hh : w ∈ H ↔ L w ≤ 5 := c ▸ member L 5 w
  have he : w ∈ H ↔ L w ≤ 6 := d ▸ member L 6 w
  have h7 := h w
  by_cases hw : w ∈ K
  · rw [lengths,ite_eq_left hw]
    exact le_antisymm (hk.mp hw) lo
  rw [lengths,ite_eq_right hw]
  have h4 := mt hk.mpr hw
  by_cases hw2 : w ∈ H
  · rw [ite_eq_left hw2]
    exact le_antisymm (hh.mp hw2) (Nat.lt_of_not_ge h4)
  rw [ite_eq_right hw2]
  exact le_antisymm h7 (Nat.lt_of_not_ge (mt he.mpr hw2))

variable {R : Type} [DecidableEq R] [Fintype R] {A : Label → Finset R}

set_option maxHeartbeats 1500000 in
theorem Bands.compare (q : Bands A) (size : Fintype.card R = 2037386)
    (L c : Label → Nat) (b z : Nat) (prefixCode : Instantaneous L c b z)
    (h : ∀ w, L w ≤ 7) (hb : b ≤ 7) (f : R → Label) (ok : ∀ r, r ∈ A (f r)) :
    17682430 ≤ Unbounded.bits L b f ∧ (b ≠ 2 ∨ L ≠ lengths K → 17683544 ≤ Unbounded.bits L b f) := by
  have len : ∀ w, 1 ≤ L w ∧ L w ≤ 7 := fun w => ⟨prefixCode.lengths w,h w⟩
  have cap := slots7 prefixCode h hb
  rw [Slots,slots_sum L len,show Fintype.card Label = 57 by simp [Label]] at cap
  have tot := length_sum (L ∘ f) (fun r => len (f r))
  rw [size] at tot
  have h1 := q.at3.rate L f ok 1
  have h2 := q.at3.rate L f ok 2
  have h3 := q.at3.rate L f ok 3
  have h4 := q.at4.rate L f ok 4
  have h5 := q.at5.rate L f ok 5
  have h6 := q.at6.rate L f ok 6
  have hd := priced_branch prefixCode.length hb
  have total : 17682430 + fine b 2 1114 + fine (tier L 3) ∅ 1114 +
      fine (tier L 4) K 1114 + fine (tier L 5) H 1114 +
      fine (tier L 6) H 1114 ≤ Unbounded.bits L b f := by
    change _ ≤ 757602*7 + 757104*b + (∑ r, (L ∘ f) r) + 498
    omega
  refine ⟨by omega,fun ne => ?_⟩
  by_contra! cheaper
  have eq : b = 2 := equality (by omega)
  have leq := lock L h (equality (by omega)) (equality (by omega))
    (equality (by omega)) (equality (by omega))
  exact ne.elim (fun e => e eq) (fun e => e leq)

theorem attained (q : Ledger A) (D : Finset Label) (dh : D ⊆ H)
    (loss : Nat) (hitCount : (D.biUnion A).card + loss = 566712) :
    ∃ f : R → Label, (∀ r, r ∈ A (f r)) ∧ Unbounded.bits (lengths D) 2 f = 17682430 + loss := by
  have select (r : R) : ∃ w, r ∈ A w ∧ lengths D w +
      unitAt (D.biUnion A) r + 2 * unitAt (H.biUnion A) r = 7 := by
    by_cases md : r ∈ D.biUnion A
    · obtain ⟨w,hw,e⟩ := mem_biUnion.mp md
      have mh : r ∈ H.biUnion A := mem_biUnion.mpr ⟨w,dh hw,e⟩
      exact ⟨w,e,by simp [lengths,hw,unitAt,md,mh]⟩
    by_cases mh : r ∈ H.biUnion A
    · obtain ⟨w,hw,e⟩ := mem_biUnion.mp mh
      have hd : w ∉ D := fun he => md (mem_biUnion.mpr ⟨w,he,e⟩)
      exact ⟨w,e,by simp [lengths,hw,hd,unitAt,md,mh]⟩
    obtain ⟨w,e⟩ := q.valid r
    have hd : w ∉ D := fun he => md (mem_biUnion.mpr ⟨w,he,e⟩)
    have hh : w ∉ H := fun he => mh (mem_biUnion.mpr ⟨w,he,e⟩)
    exact ⟨w,e,by simp [lengths,hh,hd,unitAt,md,mh]⟩
  let f := fun r => Classical.choose (select r)
  have good := fun r => Classical.choose_spec (select r)
  refine ⟨f, fun r => (good r).1, ?_⟩
  have total := sum_const_nat (s := univ) (f := fun r => lengths D (f r) +
      unitAt (D.biUnion A) r + 2 * unitAt (H.biUnion A) r)
      (m := 7) (fun r _ => (good r).2)
  simp only [sum_add_distrib,← mul_sum,unit_total,q.middle,card_univ,q.sites] at total
  unfold Unbounded.bits
  omega

def Capped (b : Batch) : Prop :=
  Instantaneous (lengths K) words7 2 0 ∧ (∀ w, lengths K w ≤ 7) ∧
  (∃ f : Index b → Label, Valid b f ∧ charge b (lengths K) 2 f = 17682430) ∧
  Instantaneous (lengths K') (words7 ∘ swap) 2 0 ∧
  (∀ w, lengths K' w ≤ 7) ∧ lengths K' ≠ lengths K ∧
  (∃ f : Index b → Label, Valid b f ∧ charge b (lengths K') 2 f = 17683544) ∧
  ∀ (L c : Label → Nat) (d z : Nat), Instantaneous L c d z →
    (∀ w, L w ≤ 7) → d ≤ 7 → ∀ f : Index b → Label, Valid b f →
      17682430 ≤ charge b L d f ∧ (d ≠ 2 ∨ L ≠ lengths K → 17683544 ≤ charge b L d f)

theorem capped {b : Batch} (q : Checked b 498 757602 757104 2037386 sum349)
    (u : Done b z64) : Capped b := by
  have d := q.incidenceLedger
  have t := bands q.sites (show Totals (tally b.trace.sites) from q.columns.symm ▸ sums) u
  unfold Capped
  simp only [valid_iff,q.charge_eq]
  refine ⟨code7.instant,within K,?_,other7.1.instant,within K',other7.2,?_,t.compare d.sites⟩
  · exact attained d K leaders.2.2.1 0 t.top
  · exact attained d K' leaders.2.2.2 1114 (by rw [t.second])

end Counted.Small

import PerfectSTS19.Pricing

/-!
# Pricing an instantaneous action code with unbounded word lengths

The hypotheses state finite incidence measurements on the fixed forest.
The proof charges only full slots at depth ten. A longer word is charged
zero slots, and its excess length is paid by sites forced to use that
label. The actual attaining code has maximum length eight.
-/

open Finset

namespace Pricing.Unbounded

universe u v
variable {W : Type u} {R : Type v} [DecidableEq W] [DecidableEq R]
variable [Fintype W] [Fintype R]

/-- The number of whole slots at depth ten. No bound on n is needed. -/
def slots (n : ℕ) : ℕ := if n ≤ 10 then 2^(10-n) else 0

def words (v n : ℕ) : Finset ℕ :=
  (range (slots n)).image (fun i => i * 2^n + v)

theorem words_card (v n : ℕ) : (words v n).card = slots n := by
  have hi : Function.Injective (fun i : ℕ => i * 2^n + v) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right (by exact Nat.pow_pos (by decide : 0 < 2))
      (Nat.add_right_cancel h)
  rw [words, card_image_of_injective _ hi, card_range]

theorem words_subset {v n : ℕ} (hv : v < 2^n) : words v n ⊆ range 1024 := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [mem_range,slots] at hi
  split at hi
  · rename_i hn
    rw [mem_range]
    calc
      i * 2^n + v < i * 2^n + 2^n := Nat.add_lt_add_left hv _
      _ = (i+1)*2^n := (Nat.succ_mul i _).symm
      _ ≤ 2^(10-n)*2^n := Nat.mul_le_mul_right _ hi
      _ = 1024 := by rw [← pow_add, Nat.sub_add_cancel hn]; rfl
  · omega

def Capacity (L : W → ℕ) (b : ℕ) : Prop := slots b + ∑ w, slots (L w) ≤ 1024

omit [DecidableEq W] in
/-- Any prefix code gives disjoint sets of whole depth-ten extensions.
Only the displayed necessary condition on the words is used. -/
theorem kraft (L c : W → ℕ) (b d : ℕ)
    (sym : ∀ w, c w < 2^(L w)) (des : d < 2^b)
    (distinct : ∀ i j, i ≠ j → Disjoint (words (c i) (L i)) (words (c j) (L j)))
    (sep : ∀ w, Disjoint (words d b) (words (c w) (L w))) : Capacity L b := by
  let F := fun w => words (c w) (L w)
  have hp : (↑(univ : Finset W) : Set W).PairwiseDisjoint F :=
    fun i _ j _ h => distinct i j h
  have hd : Disjoint (words d b) (univ.biUnion F) := by
    rw [disjoint_left]
    intro k hk h
    obtain ⟨w, _, hw⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (sep w) hk hw
  have sub : words d b ∪ univ.biUnion F ⊆ range 1024 := by
    intro k hk
    rcases mem_union.mp hk with h|h
    · exact words_subset des h
    · obtain ⟨w,_,hw⟩ := mem_biUnion.mp h
      exact words_subset (sym w) hw
  have h := card_le_card sub
  rw [card_union_of_disjoint hd,card_biUnion hp,card_range] at h
  simpa only [F, words_card, Capacity] using h

def refund (n : ℕ) : ℕ := if n ≤ 8 then 0 else if n = 9 then 2 else if n = 10 then 3 else 4

theorem slot_formula {n : ℕ} (h : 0 < n) :
    slots n + refund n = 4 + 4*lit n 7 + 8*lit n 6 + 16*lit n 5 +
      32*lit n 4 + 64*lit n 3 + 128*lit n 2 + 256*lit n 1 := by
  by_cases hn : n ≤ 10
  · interval_cases n <;> decide
  · simp [slots,refund,lit,hn,show n ≠ 10 by omega, show n ≠ 9 by omega,
      show ¬ n ≤ 8 by omega, show ¬ n ≤ 7 by omega, show ¬ n ≤ 6 by omega,
      show ¬ n ≤ 5 by omega, show ¬ n ≤ 4 by omega, show ¬ n ≤ 3 by omega,
      show ¬ n ≤ 2 by omega, show ¬ n ≤ 1 by omega]

theorem length_formula {n : ℕ} (h : 0 < n) :
    n + lit n 7 + lit n 6 + lit n 5 + lit n 4 + lit n 3 + lit n 2 + lit n 1 =
      8 + (n-8) := by
  by_cases hn : n ≤ 7
  · interval_cases n <;> decide
  · simp [lit,hn,show ¬ n ≤ 6 by omega,show ¬ n ≤ 5 by omega,
      show ¬ n ≤ 4 by omega,show ¬ n ≤ 3 by omega,show ¬ n ≤ 2 by omega,
      show ¬ n ≤ 1 by omega]
    omega

omit [DecidableEq W] in
theorem slots_total (L : W → ℕ) (len : ∀ w, 0 < L w) :
    (∑ w, slots (L w)) + (∑ w, refund (L w)) =
      Fintype.card W * 4 + 4*count L 7 + 8*count L 6 + 16*count L 5 +
      32*count L 4 + 64*count L 3 + 128*count L 2 + 256*count L 1 := by
  rw [← sum_add_distrib]
  simp only [slot_formula (len _), sum_add_distrib, ← mul_sum,
    sum_const_nat (s := @univ W _) (f := fun _ => 4) (m := 4) (by intros; rfl),
    card_univ, count]

omit [DecidableEq R] in
theorem lengths_total (L : R → ℕ) (len : ∀ r, 0 < L r) :
    (∑ r, L r) + count L 7 + count L 6 + count L 5 + count L 4 +
     count L 3 + count L 2 + count L 1 = Fintype.card R * 8 + ∑ r, (L r-8) := by
  have h := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun r _ => length_formula (len r))
  simpa only [sum_add_distrib, count, card_univ,
    sum_const_nat (s := @univ R _) (f := fun _ => 8) (m := 8) (by intros; rfl)] using h

/-- Sites on which no choice of any other label is possible. -/
def forced (A : W → Finset R) (w : W) :=
  (A w).filter (fun r => ∀ v, r ∈ A v → v = w)

theorem tail_point {m : ℕ} (h : 3700 ≤ m) (n : ℕ) :
    3700 * refund n ≤ m*(n-8) + (7400-m) := by
  by_cases ht : n ≤ 8
  · simp [refund,ht]
  by_cases h9 : n = 9
  · subst n; simp [refund]; omega
  by_cases h10 : n = 10
  · subst n; simp [refund]; omega
  have := Nat.mul_le_mul_left m (show 3 ≤ n-8 by omega)
  simp only [refund,ht,h9,h10,↓reduceIte]
  omega

theorem tail_cost (A : W → Finset R) (L : W → ℕ) (f : R → W)
    (ok : ∀ r, r ∈ A (f r))
    (single : ∀ w, 3700 ≤ (forced A w).card)
    (deficit : (∑ w, (7400 - (forced A w).card)) ≤ 681) :
    3700*(∑ w, refund (L w)) ≤ (∑ r, (L (f r)-8)) + 681 := by
  have per (w : W) :
      3700 * refund (L w) ≤ (∑ r ∈ univ.filter (fun r => f r = w), (L (f r)-8)) +
        (7400-(forced A w).card) := by
    have sub : forced A w ⊆ univ.filter (fun r => f r = w) := by
      intro r hr
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2 _ (ok r)⟩
    rw [sum_const_nat (m := L w - 8) (by intro r hr; rw [(mem_filter.mp hr).2])]
    exact (tail_point (single w) (L w)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_le_card sub)) _)
  have all := sum_le_sum (s := univ) (fun w _ => per w)
  rw [← mul_sum, sum_add_distrib, sum_fiberwise] at all
  omega

def fine {X : Type*} [DecidableEq X] (i j : X) (gap : ℕ := 341) : ℕ := if i = j then 0 else gap

/-- Any set except the named one loses at least the stated gap. -/
def Band (A : W → Finset R) (p K : ℕ) (G : Finset W) (gap : ℕ := 341) : Prop :=
  ∀ U : Finset W, (U.biUnion A).card + fine U G gap ≤ K + p*U.card

/-- Check only subsets of H. At the selected subset G every additional
outside symbol must fall short of its price by at least the gap. -/
def Separated (A : W → Finset R) (H G : Finset W) (p K : ℕ) : Prop :=
  (G.biUnion A).card ≤ K + p * G.card ∧
  (∀ w ∉ H, (A w \ G.biUnion A).card + 341 ≤ p) ∧
  ∀ E : Finset W, E ⊆ H → E ≠ G →
    (E.biUnion A).card + (∑ w ∈ univ \ H, ((A w \ E.biUnion A).card - p))
      + 341 ≤ K + p * E.card

omit [Fintype R] in
theorem Separated.band {A : W → Finset R} {H G : Finset W} {p K : ℕ}
    (test : Separated A H G p K) : Band A p K G := by
  intro U
  let E := U ∩ H
  let D := U \ H
  let B := E.biUnion A
  have sub : U.biUnion A ⊆ B ∪ D.biUnion (fun w => A w \ B) := by
    intro r hr
    obtain ⟨w,hw,hrw⟩ := mem_biUnion.mp hr
    by_cases hb : r ∈ B
    · exact mem_union_left _ hb
    · have hn : w ∉ H := fun h => hb (mem_biUnion.mpr ⟨w,mem_inter.mpr ⟨hw,h⟩,hrw⟩)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨w,mem_sdiff.mpr ⟨hw,hn⟩,mem_sdiff.mpr ⟨hrw,hb⟩⟩)
  have base : (U.biUnion A).card ≤ B.card + ∑ w ∈ D, (A w \ B).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have add : p * E.card + p * D.card = p * U.card := by
    rw [← Nat.left_distrib, card_inter_add_card_sdiff]
  by_cases h : E = G
  · subst G
    have h₀ : B.card ≤ K + p * E.card := test.1
    have step : (∑ w ∈ D, (A w \ B).card) + 341*D.card ≤ p*D.card := by
      have point (w) (hw : w ∈ D) : (A w \ B).card + 341 ≤ p :=
        test.2.1 w (mem_sdiff.mp hw).2
      have hs := sum_le_sum point
      rw [sum_add_distrib,
          sum_const_nat (s := D) (f := fun _ => 341) (m := 341) (by intros; rfl),
          sum_const_nat (s := D) (f := fun _ => p) (m := p) (by intros; rfl),
          Nat.mul_comm D.card p, Nat.mul_comm D.card 341] at hs
      exact hs
    unfold fine
    split
    · omega
    · rename_i hn
      have hd : 0 < D.card := by
        by_contra! hz
        have he : E.card + D.card = U.card := card_inter_add_card_sdiff _ _
        have hsub : E ⊆ U := inter_subset_left
        exact hn (eq_of_subset_of_card_le hsub (by omega)).symm
      omega
  · have testE := test.2.2 E inter_subset_right h
    change B.card + (∑ w ∈ univ \ H, ((A w \ B).card - p)) + 341 ≤ K + p * E.card at testE
    have hd : D ⊆ univ \ H := sdiff_subset_sdiff (subset_univ _) (by exact fun _ h => h)
    have step : (∑ w ∈ D, (A w \ B).card) ≤
        (∑ w ∈ univ \ H, ((A w \ B).card - p)) + p * D.card := by
      calc
        _ ≤ ∑ w ∈ D, (((A w \ B).card - p) + p) := sum_le_sum fun _ _ => by omega
        _ = (∑ w ∈ D, ((A w \ B).card - p)) + p * D.card := by
          rw [sum_add_distrib, sum_const_nat (s := D) (f := fun _ => p) (m := p) (by intros; rfl),
            Nat.mul_comm D.card p]
        _ ≤ _ := Nat.add_le_add_right (sum_le_sum_of_subset hd) _
    unfold fine
    split <;> omega

omit [Fintype R] in
/-- Use a large tier directly. Sites forced to take a missing good label
cannot be recovered by any new label, even if others overlap. -/
theorem band25 (A : W → Finset R) (T : Finset W)
    (size : T.card = 25) (hit : (T.biUnion A).card = 1724682)
    (lower : ∀ w ∈ T, 15209 ≤ (forced A w).card)
    (upper : ∀ w ∉ T, (A w \ T.biUnion A).card ≤ 13069) :
    Band A 14400 1364682 T 809 := by
  intro U
  let E := T \ U
  let D := U \ T
  let B := T.biUnion A
  let M := E.biUnion (forced A)
  let G := D.biUnion (fun w => A w \ B)
  have hp : (↑E : Set W).PairwiseDisjoint (forced A) := by
    intro i _ j _ hij
    change Disjoint (forced A i) (forced A j)
    rw [disjoint_left]
    intro r hi hj
    exact hij ((mem_filter.mp hj).2 i (mem_filter.mp hi).1)
  have loss : 15209 * E.card ≤ M.card := by
    unfold M
    rw [card_biUnion hp, Nat.mul_comm, ← sum_const_nat
      (s := E) (f := fun _ => 15209) (m := 15209) (by intros; rfl)]
    exact sum_le_sum (fun w hw => lower w (mem_sdiff.mp hw).1)
  have gain : G.card ≤ 13069 * D.card := by
    rw [Nat.mul_comm, ← sum_const_nat
      (s := D) (f := fun _ => 13069) (m := 13069) (by intros; rfl)]
    exact card_biUnion_le.trans (sum_le_sum (fun w hw => upper w (mem_sdiff.mp hw).2))
  have dis : Disjoint (U.biUnion A) M := by
    rw [disjoint_left]
    intro r hu hm
    obtain ⟨u,hu,hru⟩ := mem_biUnion.mp hu
    obtain ⟨w,hw,hrw⟩ := mem_biUnion.mp hm
    have eq := (mem_filter.mp hrw).2 u hru
    exact (mem_sdiff.mp hw).2 (eq ▸ hu)
  have sub : (U.biUnion A) ∪ M ⊆ B ∪ G := by
    intro r hr
    rcases mem_union.mp hr with h|h
    · obtain ⟨u,hu,hru⟩ := mem_biUnion.mp h
      by_cases hb : r ∈ B
      · exact mem_union_left _ hb
      have ht : u ∉ T := fun ht => hb (mem_biUnion.mpr ⟨u,ht,hru⟩)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨u,mem_sdiff.mpr ⟨hu,ht⟩,mem_sdiff.mpr ⟨hru,hb⟩⟩)
    · obtain ⟨w,hw,hrw⟩ := mem_biUnion.mp h
      exact mem_union_left _ (mem_biUnion.mpr
        ⟨w,(mem_sdiff.mp hw).1,(mem_filter.mp hrw).1⟩)
  have cover := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint dis] at cover
  have he : (T ∩ U).card + E.card = T.card := card_inter_add_card_sdiff _ _
  have hd : (T ∩ U).card + D.card = U.card := by
    rw [inter_comm]
    exact card_inter_add_card_sdiff _ _
  change B.card = 1724682 at hit
  unfold fine
  split
  · omega
  · rename_i hn
    have pos : 0 < D.card ∨ 0 < E.card := by
      by_contra! h
      have ds : U ⊆ T := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by exact Nat.eq_zero_of_le_zero h.1))
      have es : T ⊆ U := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by exact Nat.eq_zero_of_le_zero h.2))
      exact hn (Subset.antisymm ds es)
    omega

def tier (L : W → ℕ) (k : ℕ) := univ.filter (fun w => L w ≤ k)

theorem Band.rate {A : W → Finset R} {p K : ℕ} {G : Finset W} {gap : ℕ} (h : Band A p K G gap)
    (L : W → ℕ) (f : R → W) (ok : ∀ r, r ∈ A (f r)) (k : ℕ) :
    count (L ∘ f) k + fine (tier L k) G gap ≤ K + p * count L k := by
  rw [count_eq, count_eq]
  refine (Nat.add_le_add_right (card_le_card ?_) _).trans (h (tier L k))
  intro r hr
  exact mem_biUnion.mpr ⟨f r,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2⟩,ok r⟩

theorem descent {b : ℕ} (hb : 0 < b) :
    2435808 + fine b 2 164496 ≤ 757104*b + 3600*slots b := by
  by_cases h : b ≤ 3
  · interval_cases b <;> decide
  · unfold fine
    split <;> omega

theorem fine_small {X : Type*} [DecidableEq X] {i j : X} (h : fine i j < 341) : i = j := by
  unfold fine at h
  split at h <;> omega

def bits (L : W → ℕ) (b : ℕ) (f : R → W) : ℕ :=
  757602 * 7 + 757104 * b + (∑ r, L (f r)) + 498

def target (G H T : Finset W) (w : W) : ℕ :=
  if w ∈ G then 4 else if w ∈ H then 5 else if w ∈ T then 7 else 8

omit [DecidableEq W] in
theorem tier_card (L : W → ℕ) (k : ℕ) : count L k = (tier L k).card := count_eq L k

omit [DecidableEq W] in
theorem member (L : W → ℕ) (k : ℕ) (w : W) : w ∈ tier L k ↔ L w ≤ k :=
  mem_filter.trans (and_iff_right (mem_univ _))

/-- A shortfall of at most 681 from forced sites is harmless.
With descent length two, the slot requirement above depth eight
is a multiple of four. When the last tier has size 25 it is even
a multiple of eight. Otherwise that tier already loses 809. -/
theorem short_budget {b k m fees excess credit : ℕ}
    (hb : 0 < b) (last : k ≠ 25 → 809 ≤ fees)
    (cap : 228 + 4*k + 8*m + slots b ≤ 1024 + credit)
    (tail : 3700*credit ≤ excess + 681)
    (near : 757104*b + excess + fees + 3600*1024 <
      2435808 + 3600*(228 + 4*k + 8*m) + 341) :
    b = 2 ∧ fees < 341 := by
  have branch := descent hb
  have eq : b = 2 := by
    by_contra ne
    simp only [fine,ite_eq_right ne] at branch
    omega
  refine ⟨eq,?_⟩
  subst b
  have h₂ : slots 2 = 256 := rfl
  by_cases hk : k = 25
  · subst k
    rcases le_or_gt m 55 with h|h <;> omega
  · have := last hk
    rcases le_or_gt (k+2*m) 135 with h|h <;> omega

set_option maxHeartbeats 1500000 in
theorem priced (A : W → Finset R) (G H T : Finset W)
    (hw : Fintype.card W = 57) (hr : Fintype.card R = 2037386)
    (hg : G.card = 7) (hh : H.card = 9) (ht : T.card = 25)
    (r₁ : Band A 230400 0 ∅) (r₄ : Band A 115200 384728 G)
    (r₅ : Band A 57600 896840 H) (r₆ : Band A 28800 1156040 H)
    (r₇ : Band A 14400 1364682 T 809)
    (single : ∀ w, 3700 ≤ (forced A w).card)
    (deficit : (∑ w, (7400 - (forced A w).card)) ≤ 681)
    (L : W → ℕ) (b : ℕ) (len : ∀ w, 0 < L w) (hb : 0 < b)
    (capacity : Capacity L b) (f : R → W) (ok : ∀ r, r ∈ A (f r)) :
    17370718 ≤ bits L b f ∧ (bits L b f < 17371059 → b = 2 ∧ L = target G H T) := by
  have a₁ := r₁.rate L f ok 1
  have a₂ := r₁.rate L f ok 2
  have a₃ := r₁.rate L f ok 3
  have a₄ := r₄.rate L f ok 4
  have a₅ := r₅.rate L f ok 5
  have a₆ := r₆.rate L f ok 6
  have a₇ := r₇.rate L f ok 7
  have lengths := lengths_total (L ∘ f) (fun r => len (f r))
  simp only [Function.comp_apply, hr] at lengths
  unfold bits
  by_cases hnear : 757602*7 + 757104*b + (∑ r, L (f r)) + 498 < 17371059
  · let fees := fine (tier L 1) ∅ + fine (tier L 2) ∅ +
        fine (tier L 3) ∅ + fine (tier L 4) G + fine (tier L 5) H +
        fine (tier L 6) H + fine (tier L 7) T 809
    let m := count L 6 + 2*count L 5 + 4*count L 4 + 8*count L 3 +
        16*count L 2 + 32*count L 1
    have last : count L 7 ≠ 25 → 809 ≤ fees := by
      intro ne
      have neq : tier L 7 ≠ T := fun e => ne (by rw [tier_card, e, ht])
      have h : fine (tier L 7) T 809 = 809 := ite_eq_right neq
      unfold fees
      omega
    have cap : 228 + 4*count L 7 + 8*m + slots b ≤ 1024 + ∑ w, refund (L w) := by
      have total := slots_total L len
      rw [hw] at total
      unfold Capacity at capacity
      unfold m
      omega
    have near : 757104*b + (∑ r, (L (f r)-8)) + fees + 3600*1024 <
        2435808 + 3600*(228 + 4*count L 7 + 8*m) + 341 := by
      unfold m fees
      omega
    obtain ⟨c₀,small⟩ := short_budget hb last cap (tail_cost A L f ok single deficit) near
    unfold fees at small
    have c₁ : tier L 1 = ∅ := fine_small (by omega)
    have c₂ : tier L 2 = ∅ := fine_small (by omega)
    have c₃ : tier L 3 = ∅ := fine_small (by omega)
    have c₄ : tier L 4 = G := fine_small (by omega)
    have c₅ : tier L 5 = H := fine_small (by omega)
    have c₆ : tier L 6 = H := fine_small (by omega)
    have c₇ : tier L 7 = T := by
      by_contra ne
      have h : fine (tier L 7) T 809 = 809 := ite_eq_right ne
      omega
    simp only [tier_card L, c₁,c₂,c₃,c₄,c₅,c₆,c₇,card_empty,hg,hh,ht] at a₁ a₂ a₃ a₄ a₅ a₆ a₇
    have tiny : (∑ r, (L (f r)-8)) < 341 := by omega
    refine ⟨by omega,fun _ => ⟨c₀,?_⟩⟩
    funext w
    have h₈ : L w ≤ 8 := by
      by_contra! longer
      have hle : (forced A w).card ≤ ∑ r, (L (f r)-8) := by
        calc
          _ = ∑ _r ∈ forced A w, (1:ℕ) := by simp
          _ ≤ ∑ r ∈ forced A w, (L (f r)-8) := sum_le_sum (fun r hrw => by
            rw [(mem_filter.mp hrw).2 _ (ok r)]
            omega)
          _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
      have := single w
      omega
    have h₃ : ¬ L w ≤ 3 := by rw [← member,c₃]; simp
    have h₄ : w ∈ G ↔ L w ≤ 4 := c₄ ▸ member L 4 w
    have h₅ : w ∈ H ↔ L w ≤ 5 := c₅ ▸ member L 5 w
    have h₆ : w ∈ H ↔ L w ≤ 6 := c₆ ▸ member L 6 w
    have h₇ : w ∈ T ↔ L w ≤ 7 := c₇ ▸ member L 7 w
    have h56 : L w ≤ 6 → L w ≤ 5 := fun h => h₅.mp (h₆.mpr h)
    simp only [target,h₄,h₅,h₇]
    by_cases h : L w ≤ 6
    · have h' := h56 h
      split_ifs <;> omega
    · split_ifs <;> omega
  · omega

/-- The numerical hypotheses concern finite incidence sets, independently
of the choice of code. Every competitor with a different length assignment
costs at least 341 more bits. There is no maximum word length assumption. -/
theorem lower_bound (A : W → Finset R) (G H T : Finset W)
    (hw : Fintype.card W = 57) (hr : Fintype.card R = 2037386)
    (hg : G.card = 7) (hh : H.card = 9) (ht : T.card = 25)
    (e₁ : Separated A H ∅ 230400 0)
    (e₄ : Separated A H G 115200 384728)
    (e₅ : Separated A H H 57600 896840)
    (e₆ : Separated A H H 28800 1156040)
    (hit : (T.biUnion A).card = 1724682)
    (lower : ∀ w ∈ T, 15209 ≤ (forced A w).card)
    (upper : ∀ w ∉ T, (A w \ T.biUnion A).card ≤ 13069)
    (single : ∀ w, 3700 ≤ (forced A w).card)
    (deficit : (∑ w, (7400 - (forced A w).card)) ≤ 681)
    (L : W → ℕ) (b : ℕ) (len : ∀ w, 0 < L w) (hb : 0 < b)
    (capacity : Capacity L b) (f : R → W) (ok : ∀ r, r ∈ A (f r)) :
    17370718 ≤ bits L b f ∧ (bits L b f < 17371059 → b = 2 ∧ L = target G H T) :=
  priced A G H T hw hr hg hh ht e₁.band e₄.band e₅.band e₆.band
    (band25 A T ht hit lower upper) single deficit L b len hb capacity f ok

def unitAt (U : Finset R) (r : R) : ℕ := if r ∈ U then 1 else 0

theorem unit_total (U : Finset R) : ∑ r, unitAt U r = U.card := by
  unfold unitAt
  rw [sum_boole]
  simp

omit [Fintype W] in
/-- Equality uses a witness from the first nonempty layer at each site.
The tree shape and the validity sets do not depend on these choices. -/
theorem attain (A : W → Finset R) (G H T : Finset W) (loss : ℕ)
    (hr : Fintype.card R = 2037386) (gh : G ⊆ H) (ht : H ⊆ T)
    (g : (G.biUnion A).card + loss = 1191128) (h : (H.biUnion A).card = 1415240)
    (t : (T.biUnion A).card = 1724682) (valid : ∀ r, ∃ w, r ∈ A w) :
    ∃ f : R → W, (∀ r, r ∈ A (f r)) ∧ bits (target G H T) 2 f = 17370718 + loss := by
  have select (r : R) :
      ∃ w, r ∈ A w ∧ target G H T w + unitAt (G.biUnion A) r +
        2 * unitAt (H.biUnion A) r + unitAt (T.biUnion A) r = 8 := by
    by_cases bg : r ∈ G.biUnion A
    · obtain ⟨w,hw,hwr⟩ := mem_biUnion.mp bg
      have bh := mem_biUnion.mpr (show ∃ i ∈ H, r ∈ A i from ⟨w,gh hw,hwr⟩)
      have bt := mem_biUnion.mpr (show ∃ i ∈ T, r ∈ A i from ⟨w,ht (gh hw),hwr⟩)
      exact ⟨w,hwr,by simp [target,unitAt,hw,bg,bh,bt]⟩
    by_cases bh : r ∈ H.biUnion A
    · obtain ⟨w,hw,hwr⟩ := mem_biUnion.mp bh
      have ng : w ∉ G := fun e => bg (mem_biUnion.mpr ⟨w,e,hwr⟩)
      have bt : r ∈ T.biUnion A := mem_biUnion.mpr ⟨w,ht hw,hwr⟩
      exact ⟨w,hwr,by simp [target,unitAt,hw,ng,bg,bh,bt]⟩
    by_cases bt : r ∈ T.biUnion A
    · obtain ⟨w,hw,hwr⟩ := mem_biUnion.mp bt
      have ng : w ∉ G := fun e => bg (mem_biUnion.mpr ⟨w,e,hwr⟩)
      have nh : w ∉ H := fun e => bh (mem_biUnion.mpr ⟨w,e,hwr⟩)
      exact ⟨w,hwr,by simp [target,unitAt,hw,ng,nh,bg,bh,bt]⟩
    obtain ⟨w,hwr⟩ := valid r
    have ng : w ∉ G := fun e => bg (mem_biUnion.mpr ⟨w,e,hwr⟩)
    have nh : w ∉ H := fun e => bh (mem_biUnion.mpr ⟨w,e,hwr⟩)
    have nt : w ∉ T := fun e => bt (mem_biUnion.mpr ⟨w,e,hwr⟩)
    exact ⟨w,hwr,by simp [target,unitAt,ng,nh,nt,bg,bh,bt]⟩
  let f := fun r => Classical.choose (select r)
  have good := fun r => Classical.choose_spec (select r)
  refine ⟨f, fun r => (good r).1, ?_⟩
  have total := sum_const_nat (s := univ) (f := fun r => target G H T (f r) +
    unitAt (G.biUnion A) r + 2 * unitAt (H.biUnion A) r + unitAt (T.biUnion A) r)
    (m := 8) (fun r _ => (good r).2)
  simp only [sum_add_distrib, ← mul_sum, unit_total, h, t, card_univ, hr] at total
  unfold bits
  omega

end Pricing.Unbounded

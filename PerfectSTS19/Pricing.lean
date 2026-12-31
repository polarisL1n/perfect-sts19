import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

/-!
# Lower bounds for a fixed prefix code with several legal labels per site

The hypotheses about the incidence sets are explicit. They are numerical
measurements checked independently by scripts, not hypotheses of the STS
refutation. No property of the certificate interpreter is used here.
-/

open Finset

namespace Pricing

universe u v
variable {W : Type u} {R : Type v} [DecidableEq W] [DecidableEq R]
variable [Fintype W] [Fintype R]

/-- The small set H will contain the nine centre labels. This check is
parametric in H. Its cost depends exponentially on the size of H alone. -/
def Envelope (A : W → Finset R) (H : Finset W) (p K : ℕ) : Prop :=
  ∀ E : Finset W, E ⊆ H →
    (E.biUnion A).card + ∑ w ∈ univ \ H, ((A w \ E.biUnion A).card - p)
      ≤ K + p * E.card

omit [Fintype R] in
/-- A small family of inequalities on subsets of H implies a bound on
all subsets of the full alphabet. Overlaps of extra labels are harmless. -/
theorem Envelope.bound {A : W → Finset R} {H : Finset W} {p K : ℕ}
    (test : Envelope A H p K) (T : Finset W) :
    (T.biUnion A).card ≤ K + p * T.card := by
  let E := T ∩ H
  let D := T \ H
  let B := E.biUnion A
  have hs : T.biUnion A ⊆ B ∪ D.biUnion (fun w => A w \ B) := by
    intro r hr
    obtain ⟨w,hw,hrw⟩ := mem_biUnion.mp hr
    by_cases hb : r ∈ B
    · exact mem_union_left _ hb
    · have hn : w ∉ H := fun h => hb (mem_biUnion.mpr ⟨w,mem_inter.mpr ⟨hw,h⟩,hrw⟩)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨w,mem_sdiff.mpr ⟨hw,hn⟩,mem_sdiff.mpr ⟨hrw,hb⟩⟩)
  have hd : D ⊆ univ \ H := sdiff_subset_sdiff (subset_univ _) (by exact fun _ h => h)
  have ht := test E inter_subset_right
  change B.card + ∑ w ∈ univ \ H, ((A w \ B).card - p) ≤ K + p * E.card at ht
  have hu : (∑ w ∈ D, (A w \ B).card) ≤
      (∑ w ∈ univ \ H, ((A w \ B).card - p)) + p * D.card := by
    calc
      _ ≤ ∑ w ∈ D, (((A w \ B).card - p) + p) := sum_le_sum fun _ _ => by omega
      _ = (∑ w ∈ D, ((A w \ B).card - p)) + p * D.card := by
        rw [sum_add_distrib, sum_const_nat (s := D) (f := fun _ => p) (m := p) (by intros; rfl),
          Nat.mul_comm D.card p]
      _ ≤ _ := Nat.add_le_add_right (sum_le_sum_of_subset hd) _
  have he : p * E.card + p * D.card = p * T.card := by
    rw [← Nat.left_distrib, card_inter_add_card_sdiff]
  have hb : (T.biUnion A).card ≤ B.card + ∑ w ∈ D, (A w \ B).card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  omega

def lit (n k : ℕ) : ℕ := if n ≤ k then 1 else 0

theorem lit_slots {n : ℕ} (h : 1 ≤ n ∧ n ≤ 7) :
    2^(7-n) = 1 + lit n 6 + 2*lit n 5 + 4*lit n 4 +
                 8*lit n 3 + 16*lit n 2 + 32*lit n 1 := by
  obtain ⟨_,_⟩ := h
  interval_cases n <;> decide

theorem lit_length {n : ℕ} (h : 1 ≤ n ∧ n ≤ 7) :
    n + lit n 6 + lit n 5 + lit n 4 + lit n 3 + lit n 2 + lit n 1 = 7 := by
  obtain ⟨_,_⟩ := h
  interval_cases n <;> decide

/-- A code assignment and its upper bounds need only the Kraft inequality.
A binary prefix code of maximum length seven satisfies this hypothesis by
counting its disjoint sets of seven-bit extensions. -/
def Slots (L : W → ℕ) (b : ℕ) : Prop := 2^(7-b) + ∑ w, 2^(7-L w) ≤ 128

/-- Seven-bit lookaheads beginning with a particular word, LSB first. -/
def extensions (v n : ℕ) : Finset ℕ :=
  (range (2^(7-n))).image (fun i => i * 2^n + v)

theorem extensions_card (v n : ℕ) : (extensions v n).card = 2^(7-n) := by
  have hi : Function.Injective (fun i : ℕ => i * 2^n + v) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right (by exact Nat.pow_pos (by decide : 0 < 2))
      (Nat.add_right_cancel h)
  rw [extensions, card_image_of_injective _ hi, card_range]

theorem extensions_lt {v n : ℕ} (hv : v < 2^n) (hn : n ≤ 7) :
    extensions v n ⊆ range 128 := by
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  rw [mem_range] at hi ⊢
  calc
    i * 2^n + v < i * 2^n + 2^n := Nat.add_lt_add_left hv _
    _ = (i+1) * 2^n := (Nat.succ_mul _ _).symm
    _ ≤ 2^(7-n) * 2^n := Nat.mul_le_mul_right _ hi
    _ = 128 := by rw [← pow_add, Nat.sub_add_cancel hn]; rfl

omit [DecidableEq W] in
/-- For a binary prefix code the seven-bit extensions of all symbols
are disjoint, including the descent symbol. Count them without requiring
that the code is complete. -/
theorem kraft (L c : W → ℕ) (b d : ℕ)
    (sym : ∀ w, c w < 2^(L w)) (len : ∀ w, L w ≤ 7) (des : d < 2^b) (hb : b ≤ 7)
    (distinct : ∀ i j, i ≠ j → Disjoint (extensions (c i) (L i)) (extensions (c j) (L j)))
    (sep : ∀ w, Disjoint (extensions d b) (extensions (c w) (L w))) : Slots L b := by
  let F := fun w => extensions (c w) (L w)
  have hp : (↑(univ : Finset W) : Set W).PairwiseDisjoint F :=
    fun i _ j _ h => distinct i j h
  have hd : Disjoint (extensions d b) (univ.biUnion F) := by
    rw [disjoint_left]
    intro k hk h
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (sep w) hk hw
  have sub : extensions d b ∪ univ.biUnion F ⊆ range 128 := by
    intro k hk
    rcases mem_union.mp hk with h|h
    · exact extensions_lt des hb h
    · obtain ⟨w,_,hw⟩ := mem_biUnion.mp h
      exact extensions_lt (sym w) (len w) hw
  have h := card_le_card sub
  rw [card_union_of_disjoint hd,card_biUnion hp,card_range] at h
  simpa only [F, extensions_card, Slots] using h

def count {V : Type*} [Fintype V] (f : V → ℕ) (k : ℕ) := ∑ x, lit (f x) k

omit [DecidableEq W] in
theorem slots_sum (L : W → ℕ) (len : ∀ w, 1 ≤ L w ∧ L w ≤ 7) :
    (∑ w, 2^(7-L w)) = Fintype.card W + count L 6 + 2*count L 5 +
       4*count L 4 + 8*count L 3 + 16*count L 2 + 32*count L 1 := by
  calc
    _ = ∑ w, (1 + lit (L w) 6 + 2*lit (L w) 5 + 4*lit (L w) 4 +
                 8*lit (L w) 3 + 16*lit (L w) 2 + 32*lit (L w) 1) :=
      sum_congr rfl fun w _ => lit_slots (len w)
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum,
        sum_const_nat (s := @univ W _) (f := fun _ => 1) (m := 1) (by intros; rfl),
        card_univ, Nat.mul_one, count]

omit [DecidableEq R] in
theorem length_sum (L : R → ℕ) (len : ∀ r, 1 ≤ L r ∧ L r ≤ 7) :
    (∑ r, L r) + count L 6 + count L 5 + count L 4 +
       count L 3 + count L 2 + count L 1 = Fintype.card R * 7 := by
  have h := sum_const_nat (s := univ)
    (f := fun r => L r + lit (L r) 6 + lit (L r) 5 + lit (L r) 4 +
      lit (L r) 3 + lit (L r) 2 + lit (L r) 1) (m := 7) (fun r _ => lit_length (len r))
  simpa only [sum_add_distrib, card_univ, count] using h

theorem count_eq {V : Type*} [Fintype V] (L : V → ℕ) (k : ℕ) :
    count L k = (univ.filter fun x => L x ≤ k).card := by
  unfold count lit
  rw [← sum_filter]
  simp

theorem Envelope.rate {A : W → Finset R} {H : Finset W} {p K : ℕ}
    (test : Envelope A H p K) (L : W → ℕ) (f : R → W) (ok : ∀ r, r ∈ A (f r)) (k : ℕ) :
    count (L ∘ f) k ≤ K + p * count L k := by
  rw [count_eq, count_eq]
  refine (card_le_card ?_).trans (test.bound _)
  intro r hr
  exact mem_biUnion.mpr ⟨f r,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2⟩,ok r⟩

theorem branch_price {b : ℕ} (hb : 1 ≤ b ∧ b ≤ 7) :
    2922208 ≤ 757104*b + 44000*2^(7-b) := by
  obtain ⟨_,_⟩ := hb
  interval_cases b <;> decide

/-- Conditional lower bound for the 498 fixed trees. The measured inputs
are exactly the four envelope tests, the cardinalities and the costs of
757602 seven-bit pivots, 757104 descents and 498 end markers. -/
theorem lower_bound (A : W → Finset R) (H : Finset W)
    (hw : Fintype.card W = 57) (hr : Fintype.card R = 2037386)
    (e1 : Envelope A H 44000 1019240)
    (e2 : Envelope A H 88000 623240)
    (e3 : Envelope A H 176000 38712)
    (e4 : Envelope A H 352000 0)
    (L : W → ℕ) (b : ℕ) (len : ∀ w, 1 ≤ L w ∧ L w ≤ 7)
    (hb : 1 ≤ b ∧ b ≤ 7) (capacity : Slots L b)
    (f : R → W) (ok : ∀ r, r ∈ A (f r)) :
    17682430 ≤ 757602*7 + 757104*b + (∑ r, L (f r)) + 498 := by
  unfold Slots at capacity
  rw [slots_sum L len,hw] at capacity
  have h := length_sum (L ∘ f) (fun r => len (f r))
  rw [hr] at h
  have h1 := e1.rate L f ok 6
  have h2 := e2.rate L f ok 5
  have h3 := e3.rate L f ok 4
  have h4 := e4.rate L f ok 3
  have h5 := e4.rate L f ok 2
  have h6 := e4.rate L f ok 1
  have hb' := branch_price hb
  change 17682430 ≤ 757602*7 + 757104*b + (∑ r, (L ∘ f) r) + 498
  omega

end Pricing

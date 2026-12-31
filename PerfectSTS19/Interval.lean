import PerfectSTS19.Unbounded

/-!
# Reducing a priced coverage bound to an interval of subsets

A label can be removed whenever even its largest possible marginal is
below the price. A label can be inserted whenever even its smallest
possible marginal exceeds the price. Both reductions retain a quantitative
strictness bound. The alphabet, family of sets and prices are arbitrary.
-/

open Finset

namespace Pricing.Interval

open Unbounded

universe u v
variable {W : Type u} {R : Type v} [DecidableEq W] [DecidableEq R]

def gain (A : W → Finset R) (B : Finset W) (w : W) : ℕ :=
  (A w \ B.biUnion A).card

omit [DecidableEq W] in
theorem gain_anti (A : W → Finset R) {B D : Finset W} (h : B ⊆ D) (w : W) :
    gain A D w ≤ gain A B w := by
  apply card_le_card
  apply sdiff_subset_sdiff (Subset.refl _)
  intro r hr
  obtain ⟨i, hi, hri⟩ := mem_biUnion.mp hr
  exact mem_biUnion.mpr ⟨i, h hi, hri⟩

theorem inserted (A : W → Finset R) (B : Finset W) (w : W) :
    ((insert w B).biUnion A).card = gain A B w + (B.biUnion A).card := by
  have e : (insert w B).biUnion A = (A w \ B.biUnion A) ∪ B.biUnion A := by
    ext r
    simp only [biUnion_insert, mem_union, mem_sdiff]
    by_cases h : r ∈ B.biUnion A <;> simp [h]
  rw [e, card_union_of_disjoint sdiff_disjoint]
  rfl

def Bound (A : W → Finset R) (p K g : ℕ) (B L U : Finset W) : Prop :=
  ∀ D : Finset W, L ⊆ D → D ⊆ U →
    (D.biUnion A).card + fine D B g ≤ K + p * D.card

variable {A : W → Finset R} {p K g : ℕ} {B L U V : Finset W}

theorem drop (keep : L ⊆ V)
    (cheap : ∀ w ∈ U, w ∉ V → gain A L w + g ≤ p)
    (small : Bound A p K g B L V) : Bound A p K g B L U := by
  intro D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro low high
    by_cases h : D ⊆ V
    · exact small D low h
    obtain ⟨w, hw, hv⟩ := not_subset.mp h
    have hL : L ⊆ D.erase w := by
      intro v hvl
      exact mem_erase.mpr ⟨fun e => hv (e ▸ keep hvl), low hvl⟩
    have prev := ih _ (erase_ssubset hw) hL ((erase_subset _ _).trans high)
    have less := (Nat.add_le_add_right (gain_anti A hL w) g).trans (cheap w (high hw) hv)
    have eq := inserted A (D.erase w) w
    rw [insert_erase hw] at eq
    have cost : p * D.card = p * (D.erase w).card + p := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, card_erase_add_one hw]
    have fee : fine D B g ≤ g := by unfold fine; split <;> omega
    omega

theorem fill (keep : V ⊆ U)
    (rich : ∀ w ∈ V, w ∉ L → p + g ≤ gain A (U.erase w) w)
    (small : Bound A p K g B V U) : Bound A p K g B L U := by
  intro D low high
  suffices h : ∀ n, (V \ D).card = n →
      (D.biUnion A).card + fine D B g ≤ K + p * D.card from h _ rfl
  intro n
  induction n using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    intro size
    by_cases h : V ⊆ D
    · exact small D h high
    obtain ⟨w, hw, hd⟩ := not_subset.mp h
    have hdu : D ⊆ U.erase w := by
      intro v hv
      exact mem_erase.mpr ⟨fun e => hd (e ▸ hv), high hv⟩
    have ss : V \ insert w D ⊂ V \ D := by
      refine ⟨sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _), fun h' => ?_⟩
      exact (mem_sdiff.mp (h' (mem_sdiff.mpr ⟨hw,hd⟩))).2 (mem_insert_self _ _)
    have less : (V \ insert w D).card < n := size ▸ card_lt_card ss
    have prev := ih _ less (insert w D) (low.trans (subset_insert _ _))
      (insert_subset (keep hw) high) rfl
    have more := (rich w hw (fun h' => hd (low h'))).trans (gain_anti A hdu w)
    rw [inserted, card_insert_of_notMem hd, Nat.mul_succ] at prev
    have fee : fine D B g ≤ g := by unfold fine; split <;> omega
    omega

theorem finish [Fintype W] (b : Bound A p K g B ∅ univ) : Band A p K B g :=
  fun D => b D (empty_subset _) (subset_univ _)

theorem exact_set (h : (B.biUnion A).card ≤ K + p * B.card) :
    Bound A p K g B B B := by
  intro D lo hi
  rw [Subset.antisymm hi lo]
  simpa only [fine, ite_true, Nat.add_zero] using h

end Pricing.Interval

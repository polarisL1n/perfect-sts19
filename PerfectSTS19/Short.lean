import PerfectSTS19.Interval
import PerfectSTS19.Prefix

/-!
# A four-row certificate for sharp optimality

This alternative to the 512-subset test uses only cardinalities of
unions, singletons and marginal gains. The tested counts refer to
observations on the fixed forest, separate from the refutation.
-/

open Finset

namespace Pricing.Short

open Code Unbounded Pricing.Interval

def F : Finset Label := {16,17,18,35,36,37}
def J : Finset Label := insert 55 (insert 56 F)

private theorem four {D : Finset Label} (l : F ⊆ D) (u : D ⊆ J) :
    D = F ∨ D = nextG ∨ D = G ∨ D = J := by
  have a : nextG = insert 55 F := by decide +kernel
  have b : G = insert 56 F := by decide +kernel
  rw [a,b]
  have sub (i) (hi : i ∈ D) : i = 55 ∨ i = 56 ∨ i ∈ F := by
    simpa only [J, mem_insert] using u hi
  by_cases x : 55 ∈ D
  · by_cases y : 56 ∈ D
    · exact Or.inr (Or.inr (Or.inr
        (Subset.antisymm u (insert_subset x (insert_subset y l)))))
    · refine Or.inr (Or.inl (Subset.antisymm ?_ (insert_subset x l)))
      intro i hi
      rcases sub i hi with rfl|rfl|h
      · exact mem_insert_self _ _
      · exact False.elim (y hi)
      · exact mem_insert_of_mem h
  · by_cases y : 56 ∈ D
    · refine Or.inr (Or.inr (Or.inl (Subset.antisymm ?_ (insert_subset y l))))
      intro i hi
      rcases sub i hi with rfl|rfl|h
      · exact False.elim (x hi)
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem h
    · refine Or.inl (Subset.antisymm ?_ l)
      intro i hi
      rcases sub i hi with rfl|rfl|h
      · exact False.elim (x hi)
      · exact False.elim (y hi)
      · exact h

universe v
variable {R : Type v} [DecidableEq R] [Fintype R]

/-- The empirical conditions, each checked by scanning the incidence file.
No optimization over competitor codes occurs in these fields. -/
structure Ledger (A : Label → Finset R) : Prop where
  sites : Fintype.card R = 2037386
  valid : ∀ r, ∃ w, r ∈ A w
  maximum : ∀ w, (A w).card ≤ 198363
  peripheral : ∀ w ∉ H, (A w).card ≤ 51445
  essential : ∀ w ∈ F, 157815 ≤ gain A (H.erase w) w
  redundant : gain A F 54 ≤ 112176
  base : (F.biUnion A).card = 1074346
  swap : (nextG.biUnion A).card = 1190787
  win : (G.biUnion A).card = 1191128
  both : (J.biUnion A).card = 1305869
  middle : (H.biUnion A).card = 1415240
  centre : ∀ w ∈ H, 76425 ≤ gain A (univ.erase w) w
  extra : ∀ w ∉ H, gain A H w ≤ 21612
  short : (T.biUnion A).card = 1724682
  floor : ∀ w ∈ T, 15209 ≤ (forced A w).card
  ceiling : ∀ w ∉ T, gain A T w ≤ 13069
  single : ∀ w, 3700 ≤ (forced A w).card
  deficit : (∑ w, (7400 - (forced A w).card)) ≤ 681

variable {A : Label → Finset R}

omit [Fintype R] in
private theorem empty_gain (A : Label → Finset R) (w : Label) :
    gain A ∅ w = (A w).card := by simp [gain]

theorem Ledger.high (d : Ledger A) : Band A 230400 0 ∅ := by
  apply finish
  refine Interval.drop (V := ∅) (empty_subset _) ?_ (exact_set ?_)
  · intro w _ _
    rw [empty_gain]
    have := d.maximum w
    omega
  · simp

theorem Ledger.critical (d : Ledger A) : Band A 115200 384728 G := by
  apply finish
  refine Interval.drop (V := H) (empty_subset _) ?_ ?_
  · intro w _ hw
    rw [empty_gain]
    have := d.peripheral w hw
    omega
  refine fill (V := F) (by decide +kernel) ?_ ?_
  · intro w hw _
    have := d.essential w hw
    omega
  refine Interval.drop (V := J) (by decide +kernel) ?_ ?_
  · intro w hw hj
    have alone : ∀ i : Label, i ∈ H → i ∉ J → i = 54 := by decide +kernel
    rw [alone w hw hj]
    have := d.redundant
    omega
  intro D l u
  rcases four l u with rfl|rfl|rfl|rfl
  · rw [d.base]
    decide +kernel
  · rw [d.swap]
    decide +kernel
  · rw [d.win]
    decide +kernel
  · rw [d.both]
    decide +kernel

theorem Ledger.medium (d : Ledger A) (p K : ℕ)
    (lo : 28800 ≤ p) (hi : p ≤ 57600) (eq : K + p*9 = 1415240) :
    Band A p K H := by
  apply finish
  refine fill (V := H) (subset_univ _) ?_ ?_
  · intro w hw _
    have := d.centre w hw
    omega
  refine Interval.drop (V := H) (Subset.refl _) ?_ (exact_set ?_)
  · intro w _ hw
    have := d.extra w hw
    omega
  · rw [d.middle, tiers.2.2.2.1, eq]

theorem Ledger.compare (d : Ledger A) (L c : Label → ℕ) (b z : ℕ)
    (code : Instantaneous L c b z) (f : R → Label) (ok : ∀ r, r ∈ A (f r)) :
    17370718 ≤ bits L b f ∧
      (bits L b f < 17371059 → b = 2 ∧ L = width) := by
  obtain ⟨_,_,hg,hh,ht⟩ := tiers
  exact priced A G H T (by simp [Label]) d.sites hg hh ht d.high d.critical
    (d.medium _ _ (by decide) (by decide) (by decide))
    (d.medium _ _ (by decide) (by decide) (by decide))
    (band25 A T ht d.short d.floor d.ceiling) d.single d.deficit
    L b code.lengths code.length code.capacity f ok

/-- Both lengths and actual low-bit words are supplied for the winning
and second codes. Every positive-length competing prefix code is allowed. -/
theorem Ledger.sharp (d : Ledger A) :
    Instantaneous width literal 2 0 ∧
    (∃ f : R → Label, (∀ r, r ∈ A (f r)) ∧ bits width 2 f = 17370718) ∧
    Instantaneous nextWidth (literal ∘ exchange) 2 0 ∧ nextWidth ≠ width ∧
    (∃ f : R → Label, (∀ r, r ∈ A (f r)) ∧ bits nextWidth 2 f = 17371059) ∧
    ∀ (L c : Label → ℕ) (b z : ℕ), Instantaneous L c b z →
      ∀ f : R → Label, (∀ r, r ∈ A (f r)) →
        17370718 ≤ bits L b f ∧
          (b ≠ 2 ∨ L ≠ width → 17371059 ≤ bits L b f) := by
  refine ⟨prefixFree.instant, ?_, alternative.1.instant, alternative.2.1, ?_, ?_⟩
  · exact attain A G H T 0 d.sites tiers.1 tiers.2.1 d.win d.middle d.short d.valid
  · exact attain A nextG H T 341 d.sites alternative.2.2.1 tiers.2.1
      (by rw [d.swap]) d.middle d.short d.valid
  · intro L c b z hc f hf
    obtain ⟨cost,near⟩ := d.compare L c b z hc f hf
    refine ⟨cost, fun h => le_of_not_gt fun e => ?_⟩
    exact h.elim (fun n => n (near e).1) (fun n => n (near e).2)

end Pricing.Short

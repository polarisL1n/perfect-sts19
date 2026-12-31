import Counted.Sites

/-!
# Reading the incidence hypotheses from an exact sum

This is the only multi-column constant needed to close the unrestricted
code comparison. The equality to the actual scan is a separate theorem
assembled from the 498 records.
-/

namespace Counted
open Pricing.Code Pricing.Short Pricing.Unbounded Pricing.Interval Finset

def sum349 : Nat := 0x1f168a694429598484fb43522cd848ae0d064aa0720b81c6d906d8c00518d01363004b8b0134dc04a6b014114051e501373c04f73015d5004e9201338c04fb001370004fdb01402400000000000000000140e805baa014700053ea012ca80514801425c04cca0118d0044370104c003dcc00bdc403b5000da5804ba4000000000000000000469000b7080362c00de6c031d900ed7003c4300fa5804369012840047b40123f8065b401721806aec016950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002adb00b86c02b1300b3600277e00ac2c02b6200a10c026dd009f0c024c300930c01ca3008cc801fdb00a324000000000000000000957001c830088540212c00786c02280008bd0023f00096e402706009a3c0266400c35002ce100cc3402d700000000000000000004ec1012c9c0495a012a0c0483a01374c04f85012d8004ceb0151b004c54012a7004d00012c4404cbb013384000000000000000000d0c00352000cac0034a900bac00330100cd5c030af00bd08030cb00b66002deb009eb002ef800aeec035210000000000000000002fba0099e002c3800ae780270900b0bc02ce100b61c02ebf00bdd002ea600b8400387f00d51803bb900dd201bc5806ea041ab3b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b1f02790b09a6840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000276e509a1dc28afe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e6301395404aa240418900fbd003cd100f92c03b690102e80429e00fbb8040b1011f4003fff00f8a00418900fb50041ba01028416a3a05dcb01650800a4e002c8b00a57802b0b0097ac0298a00a77c026ba0096140265d008d840237d006e84021af007bb40274a05b6e01639605ecd0023fb006e18020bf00805c01d080084f00218d008abc024790096b40250d00943c02f0400ad4c0315a00af1420d620833781f9f80313f00b5cc02c4500b52002b0a00bc3c02f5380b92a02e5b80c85f02ebd00bbb00309d40bed00323d40c80e0b996c2f43e0b6bfc08a5702527808e55024780082760227bc088fc021b400806601f14407b3201dd1806eb301d87c0758f022bd82ec0f0b7c0c306db0204c00671d01bc740746c01a7140764401d5900782f01e8f40827b01f908080670273000992d02925809a7e

/-- These inequalities and equalities involve only ordinary small natural
numbers, or projections of one integer. They do not quantify over sites. -/
structure Totals (z : Nat) : Prop where
  valid : column z 348 = 2037386
  maximum : ∀ w : Label, column z w.val ≤ 198363
  outer : ∀ w : Label, w ∉ H → column z w.val ≤ 51445
  inner : ∀ w : Label, w ∉ F → column z w.val ≤ 134498
  essential : ∀ w ∈ F, 157815 ≤ column z (114+w.val)
  central : ∀ w ∈ H, 109371 ≤ column z (114+w.val)
  redundant : column z (285+54) ≤ 112176
  base : column z 342 = 1074346
  swap : column z 343 = 1190787
  win : column z 344 = 1191128
  both : column z 345 = 1305869
  middle : column z 346 = 1415240
  centre : ∀ w ∈ H, 76425 ≤ column z (57+w.val)
  extra : ∀ w : Label, w ∉ H → column z (171+w.val) ≤ 21612
  short : column z 347 = 1724682
  floor : ∀ w ∈ T, 15209 ≤ column z (57+w.val)
  ceiling : ∀ w : Label, w ∉ T → column z (228+w.val) ≤ 13069
  single : ∀ w : Label, 7046 ≤ column z (57+w.val)
  deficit : (∑ w : Label, (7400 - column z (57+w.val))) = 681

set_option maxHeartbeats 2000000 in
theorem sums : Totals sum349 := by
  constructor <;> decide +kernel

variable {xs : List Site}

theorem forced_le {W R : Type} [Fintype W] [DecidableEq W] [DecidableEq R]
    (A : W → Finset R) (w : W) :
    (forced A w).card ≤ gain A (univ.erase w) w := by
  apply card_le_card
  intro r hr
  obtain ⟨h,only⟩ := mem_filter.mp hr
  refine mem_sdiff.mpr ⟨h,?_⟩
  intro hu
  obtain ⟨v,hv,hrv⟩ := mem_biUnion.mp hu
  exact (mem_erase.mp hv).1 (only v hrv)

theorem covering (hl : xs.length = 2037386) (z : Totals (tally xs)) :
    ∀ r, ∃ w, r ∈ incidence xs w := by
  have full := (nonempty_total xs (by omega)).symm.trans z.valid
  have he : (univ.filter fun r : Occ xs => opts xs r ≠ ∅) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [full,card_univ,Fintype.card_fin,hl]
  intro r
  have mem : r ∈ (univ.filter fun r : Occ xs => opts xs r ≠ ∅) := by
    rw [he]
    exact mem_univ r
  obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr (mem_filter.mp mem).2
  exact ⟨w,(mem_incidence _ _ _).mpr hw⟩

set_option maxHeartbeats 1500000 in
theorem ledger (hl : xs.length = 2037386) (z : Totals (tally xs)) :
    Ledger (incidence xs) := by
  have h : xs.length < 4194304 := by omega
  have large (w : Label) : column (tally xs) (171+w.val) = gain (incidence xs) H w :=
    gain_total xs h H 3 (by decide) (fun _ => rfl) w
  have small (w : Label) : column (tally xs) (228+w.val) = gain (incidence xs) T w :=
    gain_total xs h T 4 (by decide) (fun _ => rfl) w
  have r54 : column (tally xs) (285+54) = gain (incidence xs) F 54 :=
    gain_total xs h F 5 (by decide) (fun _ => rfl) 54
  have fh : F ⊆ H := by decide +kernel
  constructor
  · exact (Fintype.card_fin _).trans hl
  · exact covering hl z
  · intro w
    rw [← total xs h w]
    exact z.maximum w
  · intro w hw
    rw [← total xs h w]
    exact z.outer w hw
  · intro w hw
    rw [← restricted_total xs h w (fh hw)]
    exact z.essential w hw
  · rw [← r54]
    exact z.redundant
  · exact (hits_total xs h F 0 (by decide) (fun _ => rfl)).symm.trans z.base
  · exact (hits_total xs h nextG 1 (by decide) (fun _ => rfl)).symm.trans z.swap
  · exact (hits_total xs h G 2 (by decide) (fun _ => rfl)).symm.trans z.win
  · exact (hits_total xs h J 3 (by decide) (fun _ => rfl)).symm.trans z.both
  · exact (hits_total xs h H 4 (by decide) (fun _ => rfl)).symm.trans z.middle
  · intro w hw
    apply le_trans _ (forced_le (incidence xs) w)
    rw [← forced_total xs h]
    exact z.centre w hw
  · intro w hw
    rw [← large]
    exact z.extra w hw
  · exact (hits_total xs h T 5 (by decide) (fun _ => rfl)).symm.trans z.short
  · intro w hw
    rw [← forced_total xs h]
    exact z.floor w hw
  · intro w hw
    rw [← small]
    exact z.ceiling w hw
  · intro w
    rw [← forced_total xs h]
    exact le_trans (by decide : 3700 ≤ 7046) (z.single w)
  · simp only [← forced_total xs h]
    exact z.deficit.le

/-- The numerical hypotheses of the pricing theorem follow from one
instrumented computation of the fixed forest. -/
theorem Checked.incidenceLedger {b : Batch}
    (q : Checked b 498 757602 757104 2037386 sum349) : Ledger (incidence b.trace.sites) :=
  ledger q.sites (q.columns.symm ▸ sums)

end Counted

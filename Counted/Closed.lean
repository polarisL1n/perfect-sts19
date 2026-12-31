import Counted.Histogram
import Counted.Directions
import Counted.Words

/-!
# Prices for the 498 archived records

The equalities supplied to the generic statements in `Counted.Optimal` and
`Counted.Seven` are discharged by reductions on the actual inputs.
-/

namespace Counted

theorem Checked.baseline_eq {b : Batch} (q : Checked b 498 757602 757104 2037386 sum349) :
    baseline b = 21080120 := by
  rw [baseline,q.pivots,q.descents,q.sites,q.records]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem archive_border : archive.boundary = true := by decide +kernel

theorem archive_reads : Reads archive :=
  Checked.reads archive_checked archive_border

theorem archive_ledger : Pricing.Short.Ledger (incidence archive.trace.sites) :=
  Checked.incidenceLedger archive_checked

theorem archive_optimum : Optimum archive :=
  Checked.optimum archive_checked

theorem archive_capped : Small.Capped archive :=
  Small.capped archive_checked archive_bins

theorem archive_original_charge : baseline archive = 21080120 :=
  Checked.baseline_eq archive_checked

theorem archive_words : Achieved archive :=
  achieved archive_optimum archive_capped archive_order archive_border archive_original_charge

#print Counted.Reads
#print Counted.Valid
#print Counted.charge
#print Counted.Optimum
#print Counted.Small.Capped
#print Counted.Recoded
#print Counted.baseline
#print Counted.Size
#print Counted.Achieved
#print axioms Counted.eight_format
#print axioms Counted.seven_format
#print axioms Counted.transport
#print axioms Counted.words
#print axioms Counted.achieved
#print axioms Counted.run_eq
#print axioms Counted.block_eq
#print axioms Counted.Small.compact_table
#print axioms Counted.Small.compact_down
#print axioms Counted.archive_border
#print axioms Counted.archive_reads
#print axioms Counted.archive_ledger
#print axioms Counted.archive_original_charge
#print axioms Counted.archive_optimum
#print axioms Counted.archive_capped
#print axioms Counted.archive_order
#print axioms Counted.archive_words

end Counted

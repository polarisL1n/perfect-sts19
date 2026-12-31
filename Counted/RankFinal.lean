import Counted.Histogram
import Counted.Matrices
import Counted.RankResult

/-!
# The optimal rejection order on the 498 records
-/

namespace Counted

theorem archive_classification : Ranked.Conclusions archive :=
  Ranked.classify archive_checked archive_bins archive_matrix

theorem archive_covers : Ranked.BestCovers archive.trace.sites :=
  archive_classification.best

theorem archive_maxima : Ranked.Maxima archive.trace.sites :=
  archive_classification.maxima

theorem archive_nested : Ranked.OneOrder archive.trace.sites :=
  archive_classification.order

theorem archive_majorant : Ranked.OneAssignment archive.trace.sites :=
  archive_classification.masses

theorem archive_profiles : Ranked.AllProfiles archive.trace.sites :=
  archive_classification.prices

#print Counted.Ranked.Legal
#print Counted.Ranked.FirstChoice
#print Counted.Ranked.Nested
#print Counted.Ranked.Dominant
#print Counted.Ranked.Universal
#print Counted.Ranked.Levels
#print Counted.Ranked.Tie
#print Counted.Ranked.Conclusions
#print axioms Counted.Ranked.Certificate.weighted
#print axioms Counted.Ranked.Certificate.bound
#print axioms Counted.Ranked.profile_iff
#print axioms Counted.Ranked.classify
#print axioms Counted.archive_classification
#print axioms Counted.archive_covers
#print axioms Counted.archive_maxima
#print axioms Counted.archive_nested
#print axioms Counted.archive_majorant
#print axioms Counted.archive_profiles

end Counted

import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSeven.Label
import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSeven.Catalogue

/-!
The two original STS results suffice. This module deliberately has no import
of the source design, its derived-system construction, or its target theorem.
-/

namespace Sts19

theorem noPerfectSTS19 (D : Space) (ht : Whole D) : False := by
  obtain ⟨G, hG⟩ := Frame.exists_canon D ht
  exact noCanon G hG

end Sts19

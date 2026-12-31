import Counted.Order
import Counted.Shard05

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir213 : Ordered (.single data213) :=
  Ordered.one (by decide +kernel)
theorem dir488 : Ordered (.single data488) :=
  Ordered.one (by decide +kernel)
theorem dir385 : Ordered (.single data385) :=
  Ordered.one (by decide +kernel)
theorem dir222 : Ordered (.single data222) :=
  Ordered.one (by decide +kernel)
theorem dir046 : Ordered (.single data046) :=
  Ordered.one (by decide +kernel)
theorem dir066 : Ordered (.single data066) :=
  Ordered.one (by decide +kernel)
theorem dir446 : Ordered (.single data446) :=
  Ordered.one (by decide +kernel)
theorem dir260 : Ordered (.single data260) :=
  Ordered.one (by decide +kernel)
theorem dir376 : Ordered (.single data376) :=
  Ordered.one (by decide +kernel)
theorem dir161 : Ordered (.single data161) :=
  Ordered.one (by decide +kernel)
theorem dir246 : Ordered (.single data246) :=
  Ordered.one (by decide +kernel)

theorem oriented05 : Ordered group05 :=
  (Ordered.both (Ordered.both (Ordered.both dir213 dir488) (Ordered.both dir385 (Ordered.both dir222 dir046))) (Ordered.both (Ordered.both dir066 (Ordered.both dir446 dir260)) (Ordered.both dir376 (Ordered.both dir161 dir246))))

#print axioms oriented05
end Counted

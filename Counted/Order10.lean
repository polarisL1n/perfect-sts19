import Counted.Order
import Counted.Shard10

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir308 : Ordered (.single data308) :=
  Ordered.one (by decide +kernel)
theorem dir134 : Ordered (.single data134) :=
  Ordered.one (by decide +kernel)
theorem dir467 : Ordered (.single data467) :=
  Ordered.one (by decide +kernel)
theorem dir045 : Ordered (.single data045) :=
  Ordered.one (by decide +kernel)
theorem dir465 : Ordered (.single data465) :=
  Ordered.one (by decide +kernel)
theorem dir030 : Ordered (.single data030) :=
  Ordered.one (by decide +kernel)
theorem dir326 : Ordered (.single data326) :=
  Ordered.one (by decide +kernel)
theorem dir447 : Ordered (.single data447) :=
  Ordered.one (by decide +kernel)
theorem dir267 : Ordered (.single data267) :=
  Ordered.one (by decide +kernel)
theorem dir216 : Ordered (.single data216) :=
  Ordered.one (by decide +kernel)
theorem dir450 : Ordered (.single data450) :=
  Ordered.one (by decide +kernel)

theorem oriented10 : Ordered group10 :=
  (Ordered.both (Ordered.both (Ordered.both dir308 dir134) (Ordered.both dir467 (Ordered.both dir045 dir465))) (Ordered.both (Ordered.both dir030 (Ordered.both dir326 dir447)) (Ordered.both dir267 (Ordered.both dir216 dir450))))

#print axioms oriented10
end Counted

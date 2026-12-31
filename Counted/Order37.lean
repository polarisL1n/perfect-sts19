import Counted.Order
import Counted.Shard37

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir453 : Ordered (.single data453) :=
  Ordered.one (by decide +kernel)
theorem dir400 : Ordered (.single data400) :=
  Ordered.one (by decide +kernel)
theorem dir390 : Ordered (.single data390) :=
  Ordered.one (by decide +kernel)
theorem dir196 : Ordered (.single data196) :=
  Ordered.one (by decide +kernel)
theorem dir131 : Ordered (.single data131) :=
  Ordered.one (by decide +kernel)
theorem dir429 : Ordered (.single data429) :=
  Ordered.one (by decide +kernel)
theorem dir221 : Ordered (.single data221) :=
  Ordered.one (by decide +kernel)
theorem dir325 : Ordered (.single data325) :=
  Ordered.one (by decide +kernel)
theorem dir245 : Ordered (.single data245) :=
  Ordered.one (by decide +kernel)
theorem dir440 : Ordered (.single data440) :=
  Ordered.one (by decide +kernel)

theorem oriented37 : Ordered group37 :=
  (Ordered.both (Ordered.both (Ordered.both dir453 dir400) (Ordered.both dir390 (Ordered.both dir196 dir131))) (Ordered.both (Ordered.both dir429 dir221) (Ordered.both dir325 (Ordered.both dir245 dir440))))

#print axioms oriented37
end Counted

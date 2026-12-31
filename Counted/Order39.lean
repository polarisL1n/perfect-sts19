import Counted.Order
import Counted.Shard39

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir480 : Ordered (.single data480) :=
  Ordered.one (by decide +kernel)
theorem dir099 : Ordered (.single data099) :=
  Ordered.one (by decide +kernel)
theorem dir277 : Ordered (.single data277) :=
  Ordered.one (by decide +kernel)
theorem dir362 : Ordered (.single data362) :=
  Ordered.one (by decide +kernel)
theorem dir461 : Ordered (.single data461) :=
  Ordered.one (by decide +kernel)
theorem dir414 : Ordered (.single data414) :=
  Ordered.one (by decide +kernel)
theorem dir255 : Ordered (.single data255) :=
  Ordered.one (by decide +kernel)
theorem dir436 : Ordered (.single data436) :=
  Ordered.one (by decide +kernel)
theorem dir301 : Ordered (.single data301) :=
  Ordered.one (by decide +kernel)
theorem dir279 : Ordered (.single data279) :=
  Ordered.one (by decide +kernel)

theorem oriented39 : Ordered group39 :=
  (Ordered.both (Ordered.both (Ordered.both dir480 dir099) (Ordered.both dir277 (Ordered.both dir362 dir461))) (Ordered.both (Ordered.both dir414 dir255) (Ordered.both dir436 (Ordered.both dir301 dir279))))

#print axioms oriented39
end Counted

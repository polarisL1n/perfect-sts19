import Counted.Order
import Counted.Shard25

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir413 : Ordered (.single data413) :=
  Ordered.one (by decide +kernel)
theorem dir371 : Ordered (.single data371) :=
  Ordered.one (by decide +kernel)
theorem dir320 : Ordered (.single data320) :=
  Ordered.one (by decide +kernel)
theorem dir128 : Ordered (.single data128) :=
  Ordered.one (by decide +kernel)
theorem dir417 : Ordered (.single data417) :=
  Ordered.one (by decide +kernel)
theorem dir092 : Ordered (.single data092) :=
  Ordered.one (by decide +kernel)
theorem dir261 : Ordered (.single data261) :=
  Ordered.one (by decide +kernel)
theorem dir378 : Ordered (.single data378) :=
  Ordered.one (by decide +kernel)
theorem dir278 : Ordered (.single data278) :=
  Ordered.one (by decide +kernel)
theorem dir248 : Ordered (.single data248) :=
  Ordered.one (by decide +kernel)

theorem oriented25 : Ordered group25 :=
  (Ordered.both (Ordered.both (Ordered.both dir413 dir371) (Ordered.both dir320 (Ordered.both dir128 dir417))) (Ordered.both (Ordered.both dir092 dir261) (Ordered.both dir378 (Ordered.both dir278 dir248))))

#print axioms oriented25
end Counted

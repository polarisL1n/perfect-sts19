import Counted.Order
import Counted.Shard47

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir016 : Ordered (.single data016) :=
  Ordered.one (by decide +kernel)
theorem dir028 : Ordered (.single data028) :=
  Ordered.one (by decide +kernel)
theorem dir424 : Ordered (.single data424) :=
  Ordered.one (by decide +kernel)
theorem dir136 : Ordered (.single data136) :=
  Ordered.one (by decide +kernel)
theorem dir059 : Ordered (.single data059) :=
  Ordered.one (by decide +kernel)
theorem dir473 : Ordered (.single data473) :=
  Ordered.one (by decide +kernel)
theorem dir374 : Ordered (.single data374) :=
  Ordered.one (by decide +kernel)
theorem dir126 : Ordered (.single data126) :=
  Ordered.one (by decide +kernel)
theorem dir214 : Ordered (.single data214) :=
  Ordered.one (by decide +kernel)
theorem dir361 : Ordered (.single data361) :=
  Ordered.one (by decide +kernel)

theorem oriented47 : Ordered group47 :=
  (Ordered.both (Ordered.both (Ordered.both dir016 dir028) (Ordered.both dir424 (Ordered.both dir136 dir059))) (Ordered.both (Ordered.both dir473 dir374) (Ordered.both dir126 (Ordered.both dir214 dir361))))

#print axioms oriented47
end Counted

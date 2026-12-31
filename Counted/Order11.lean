import Counted.Order
import Counted.Shard11

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir360 : Ordered (.single data360) :=
  Ordered.one (by decide +kernel)
theorem dir481 : Ordered (.single data481) :=
  Ordered.one (by decide +kernel)
theorem dir367 : Ordered (.single data367) :=
  Ordered.one (by decide +kernel)
theorem dir017 : Ordered (.single data017) :=
  Ordered.one (by decide +kernel)
theorem dir141 : Ordered (.single data141) :=
  Ordered.one (by decide +kernel)
theorem dir289 : Ordered (.single data289) :=
  Ordered.one (by decide +kernel)
theorem dir074 : Ordered (.single data074) :=
  Ordered.one (by decide +kernel)
theorem dir262 : Ordered (.single data262) :=
  Ordered.one (by decide +kernel)
theorem dir471 : Ordered (.single data471) :=
  Ordered.one (by decide +kernel)
theorem dir012 : Ordered (.single data012) :=
  Ordered.one (by decide +kernel)
theorem dir266 : Ordered (.single data266) :=
  Ordered.one (by decide +kernel)

theorem oriented11 : Ordered group11 :=
  (Ordered.both (Ordered.both (Ordered.both dir360 dir481) (Ordered.both dir367 (Ordered.both dir017 dir141))) (Ordered.both (Ordered.both dir289 (Ordered.both dir074 dir262)) (Ordered.both dir471 (Ordered.both dir012 dir266))))

#print axioms oriented11
end Counted

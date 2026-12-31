import Counted.Order
import Counted.Shard38

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir455 : Ordered (.single data455) :=
  Ordered.one (by decide +kernel)
theorem dir041 : Ordered (.single data041) :=
  Ordered.one (by decide +kernel)
theorem dir454 : Ordered (.single data454) :=
  Ordered.one (by decide +kernel)
theorem dir210 : Ordered (.single data210) :=
  Ordered.one (by decide +kernel)
theorem dir060 : Ordered (.single data060) :=
  Ordered.one (by decide +kernel)
theorem dir180 : Ordered (.single data180) :=
  Ordered.one (by decide +kernel)
theorem dir398 : Ordered (.single data398) :=
  Ordered.one (by decide +kernel)
theorem dir411 : Ordered (.single data411) :=
  Ordered.one (by decide +kernel)
theorem dir215 : Ordered (.single data215) :=
  Ordered.one (by decide +kernel)
theorem dir207 : Ordered (.single data207) :=
  Ordered.one (by decide +kernel)

theorem oriented38 : Ordered group38 :=
  (Ordered.both (Ordered.both (Ordered.both dir455 dir041) (Ordered.both dir454 (Ordered.both dir210 dir060))) (Ordered.both (Ordered.both dir180 dir398) (Ordered.both dir411 (Ordered.both dir215 dir207))))

#print axioms oriented38
end Counted

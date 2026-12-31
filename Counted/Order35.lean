import Counted.Order
import Counted.Shard35

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir407 : Ordered (.single data407) :=
  Ordered.one (by decide +kernel)
theorem dir093 : Ordered (.single data093) :=
  Ordered.one (by decide +kernel)
theorem dir212 : Ordered (.single data212) :=
  Ordered.one (by decide +kernel)
theorem dir240 : Ordered (.single data240) :=
  Ordered.one (by decide +kernel)
theorem dir014 : Ordered (.single data014) :=
  Ordered.one (by decide +kernel)
theorem dir292 : Ordered (.single data292) :=
  Ordered.one (by decide +kernel)
theorem dir051 : Ordered (.single data051) :=
  Ordered.one (by decide +kernel)
theorem dir318 : Ordered (.single data318) :=
  Ordered.one (by decide +kernel)
theorem dir177 : Ordered (.single data177) :=
  Ordered.one (by decide +kernel)
theorem dir375 : Ordered (.single data375) :=
  Ordered.one (by decide +kernel)

theorem oriented35 : Ordered group35 :=
  (Ordered.both (Ordered.both (Ordered.both dir407 dir093) (Ordered.both dir212 (Ordered.both dir240 dir014))) (Ordered.both (Ordered.both dir292 dir051) (Ordered.both dir318 (Ordered.both dir177 dir375))))

#print axioms oriented35
end Counted

import Counted.Order
import Counted.Shard32

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir069 : Ordered (.single data069) :=
  Ordered.one (by decide +kernel)
theorem dir456 : Ordered (.single data456) :=
  Ordered.one (by decide +kernel)
theorem dir321 : Ordered (.single data321) :=
  Ordered.one (by decide +kernel)
theorem dir392 : Ordered (.single data392) :=
  Ordered.one (by decide +kernel)
theorem dir472 : Ordered (.single data472) :=
  Ordered.one (by decide +kernel)
theorem dir315 : Ordered (.single data315) :=
  Ordered.one (by decide +kernel)
theorem dir399 : Ordered (.single data399) :=
  Ordered.one (by decide +kernel)
theorem dir052 : Ordered (.single data052) :=
  Ordered.one (by decide +kernel)
theorem dir487 : Ordered (.single data487) :=
  Ordered.one (by decide +kernel)
theorem dir178 : Ordered (.single data178) :=
  Ordered.one (by decide +kernel)

theorem oriented32 : Ordered group32 :=
  (Ordered.both (Ordered.both (Ordered.both dir069 dir456) (Ordered.both dir321 (Ordered.both dir392 dir472))) (Ordered.both (Ordered.both dir315 dir399) (Ordered.both dir052 (Ordered.both dir487 dir178))))

#print axioms oriented32
end Counted

import Counted.Order
import Counted.Shard24

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir309 : Ordered (.single data309) :=
  Ordered.one (by decide +kernel)
theorem dir132 : Ordered (.single data132) :=
  Ordered.one (by decide +kernel)
theorem dir188 : Ordered (.single data188) :=
  Ordered.one (by decide +kernel)
theorem dir397 : Ordered (.single data397) :=
  Ordered.one (by decide +kernel)
theorem dir067 : Ordered (.single data067) :=
  Ordered.one (by decide +kernel)
theorem dir458 : Ordered (.single data458) :=
  Ordered.one (by decide +kernel)
theorem dir143 : Ordered (.single data143) :=
  Ordered.one (by decide +kernel)
theorem dir300 : Ordered (.single data300) :=
  Ordered.one (by decide +kernel)
theorem dir117 : Ordered (.single data117) :=
  Ordered.one (by decide +kernel)
theorem dir242 : Ordered (.single data242) :=
  Ordered.one (by decide +kernel)

theorem oriented24 : Ordered group24 :=
  (Ordered.both (Ordered.both (Ordered.both dir309 dir132) (Ordered.both dir188 (Ordered.both dir397 dir067))) (Ordered.both (Ordered.both dir458 dir143) (Ordered.both dir300 (Ordered.both dir117 dir242))))

#print axioms oriented24
end Counted

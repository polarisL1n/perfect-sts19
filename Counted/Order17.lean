import Counted.Order
import Counted.Shard17

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir005 : Ordered (.single data005) :=
  Ordered.one (by decide +kernel)
theorem dir026 : Ordered (.single data026) :=
  Ordered.one (by decide +kernel)
theorem dir476 : Ordered (.single data476) :=
  Ordered.one (by decide +kernel)
theorem dir341 : Ordered (.single data341) :=
  Ordered.one (by decide +kernel)
theorem dir431 : Ordered (.single data431) :=
  Ordered.one (by decide +kernel)
theorem dir391 : Ordered (.single data391) :=
  Ordered.one (by decide +kernel)
theorem dir426 : Ordered (.single data426) :=
  Ordered.one (by decide +kernel)
theorem dir469 : Ordered (.single data469) :=
  Ordered.one (by decide +kernel)
theorem dir154 : Ordered (.single data154) :=
  Ordered.one (by decide +kernel)
theorem dir081 : Ordered (.single data081) :=
  Ordered.one (by decide +kernel)
theorem dir042 : Ordered (.single data042) :=
  Ordered.one (by decide +kernel)

theorem oriented17 : Ordered group17 :=
  (Ordered.both (Ordered.both (Ordered.both dir005 dir026) (Ordered.both dir476 (Ordered.both dir341 dir431))) (Ordered.both (Ordered.both dir391 (Ordered.both dir426 dir469)) (Ordered.both dir154 (Ordered.both dir081 dir042))))

#print axioms oriented17
end Counted

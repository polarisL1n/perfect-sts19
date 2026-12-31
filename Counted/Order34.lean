import Counted.Order
import Counted.Shard34

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir022 : Ordered (.single data022) :=
  Ordered.one (by decide +kernel)
theorem dir065 : Ordered (.single data065) :=
  Ordered.one (by decide +kernel)
theorem dir038 : Ordered (.single data038) :=
  Ordered.one (by decide +kernel)
theorem dir329 : Ordered (.single data329) :=
  Ordered.one (by decide +kernel)
theorem dir088 : Ordered (.single data088) :=
  Ordered.one (by decide +kernel)
theorem dir176 : Ordered (.single data176) :=
  Ordered.one (by decide +kernel)
theorem dir071 : Ordered (.single data071) :=
  Ordered.one (by decide +kernel)
theorem dir253 : Ordered (.single data253) :=
  Ordered.one (by decide +kernel)
theorem dir249 : Ordered (.single data249) :=
  Ordered.one (by decide +kernel)
theorem dir448 : Ordered (.single data448) :=
  Ordered.one (by decide +kernel)

theorem oriented34 : Ordered group34 :=
  (Ordered.both (Ordered.both (Ordered.both dir022 dir065) (Ordered.both dir038 (Ordered.both dir329 dir088))) (Ordered.both (Ordered.both dir176 dir071) (Ordered.both dir253 (Ordered.both dir249 dir448))))

#print axioms oriented34
end Counted

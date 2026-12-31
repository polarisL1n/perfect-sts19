import Counted.Order
import Counted.Shard03

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir097 : Ordered (.single data097) :=
  Ordered.one (by decide +kernel)
theorem dir438 : Ordered (.single data438) :=
  Ordered.one (by decide +kernel)
theorem dir366 : Ordered (.single data366) :=
  Ordered.one (by decide +kernel)
theorem dir055 : Ordered (.single data055) :=
  Ordered.one (by decide +kernel)
theorem dir228 : Ordered (.single data228) :=
  Ordered.one (by decide +kernel)
theorem dir270 : Ordered (.single data270) :=
  Ordered.one (by decide +kernel)
theorem dir118 : Ordered (.single data118) :=
  Ordered.one (by decide +kernel)
theorem dir181 : Ordered (.single data181) :=
  Ordered.one (by decide +kernel)
theorem dir299 : Ordered (.single data299) :=
  Ordered.one (by decide +kernel)
theorem dir351 : Ordered (.single data351) :=
  Ordered.one (by decide +kernel)
theorem dir238 : Ordered (.single data238) :=
  Ordered.one (by decide +kernel)

theorem oriented03 : Ordered group03 :=
  (Ordered.both (Ordered.both (Ordered.both dir097 dir438) (Ordered.both dir366 (Ordered.both dir055 dir228))) (Ordered.both (Ordered.both dir270 (Ordered.both dir118 dir181)) (Ordered.both dir299 (Ordered.both dir351 dir238))))

#print axioms oriented03
end Counted

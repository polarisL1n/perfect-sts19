import Counted.Order
import Counted.Shard20

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir405 : Ordered (.single data405) :=
  Ordered.one (by decide +kernel)
theorem dir460 : Ordered (.single data460) :=
  Ordered.one (by decide +kernel)
theorem dir101 : Ordered (.single data101) :=
  Ordered.one (by decide +kernel)
theorem dir100 : Ordered (.single data100) :=
  Ordered.one (by decide +kernel)
theorem dir423 : Ordered (.single data423) :=
  Ordered.one (by decide +kernel)
theorem dir107 : Ordered (.single data107) :=
  Ordered.one (by decide +kernel)
theorem dir234 : Ordered (.single data234) :=
  Ordered.one (by decide +kernel)
theorem dir350 : Ordered (.single data350) :=
  Ordered.one (by decide +kernel)
theorem dir358 : Ordered (.single data358) :=
  Ordered.one (by decide +kernel)
theorem dir076 : Ordered (.single data076) :=
  Ordered.one (by decide +kernel)

theorem oriented20 : Ordered group20 :=
  (Ordered.both (Ordered.both (Ordered.both dir405 dir460) (Ordered.both dir101 (Ordered.both dir100 dir423))) (Ordered.both (Ordered.both dir107 dir234) (Ordered.both dir350 (Ordered.both dir358 dir076))))

#print axioms oriented20
end Counted

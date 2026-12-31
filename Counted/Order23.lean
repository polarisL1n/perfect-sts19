import Counted.Order
import Counted.Shard23

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir422 : Ordered (.single data422) :=
  Ordered.one (by decide +kernel)
theorem dir427 : Ordered (.single data427) :=
  Ordered.one (by decide +kernel)
theorem dir434 : Ordered (.single data434) :=
  Ordered.one (by decide +kernel)
theorem dir029 : Ordered (.single data029) :=
  Ordered.one (by decide +kernel)
theorem dir285 : Ordered (.single data285) :=
  Ordered.one (by decide +kernel)
theorem dir064 : Ordered (.single data064) :=
  Ordered.one (by decide +kernel)
theorem dir377 : Ordered (.single data377) :=
  Ordered.one (by decide +kernel)
theorem dir037 : Ordered (.single data037) :=
  Ordered.one (by decide +kernel)
theorem dir384 : Ordered (.single data384) :=
  Ordered.one (by decide +kernel)
theorem dir119 : Ordered (.single data119) :=
  Ordered.one (by decide +kernel)

theorem oriented23 : Ordered group23 :=
  (Ordered.both (Ordered.both (Ordered.both dir422 dir427) (Ordered.both dir434 (Ordered.both dir029 dir285))) (Ordered.both (Ordered.both dir064 dir377) (Ordered.both dir037 (Ordered.both dir384 dir119))))

#print axioms oriented23
end Counted

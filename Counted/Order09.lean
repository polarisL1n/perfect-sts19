import Counted.Order
import Counted.Shard09

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir495 : Ordered (.single data495) :=
  Ordered.one (by decide +kernel)
theorem dir406 : Ordered (.single data406) :=
  Ordered.one (by decide +kernel)
theorem dir312 : Ordered (.single data312) :=
  Ordered.one (by decide +kernel)
theorem dir342 : Ordered (.single data342) :=
  Ordered.one (by decide +kernel)
theorem dir283 : Ordered (.single data283) :=
  Ordered.one (by decide +kernel)
theorem dir202 : Ordered (.single data202) :=
  Ordered.one (by decide +kernel)
theorem dir102 : Ordered (.single data102) :=
  Ordered.one (by decide +kernel)
theorem dir082 : Ordered (.single data082) :=
  Ordered.one (by decide +kernel)
theorem dir379 : Ordered (.single data379) :=
  Ordered.one (by decide +kernel)
theorem dir327 : Ordered (.single data327) :=
  Ordered.one (by decide +kernel)
theorem dir336 : Ordered (.single data336) :=
  Ordered.one (by decide +kernel)

theorem oriented09 : Ordered group09 :=
  (Ordered.both (Ordered.both (Ordered.both dir495 dir406) (Ordered.both dir312 (Ordered.both dir342 dir283))) (Ordered.both (Ordered.both dir202 (Ordered.both dir102 dir082)) (Ordered.both dir379 (Ordered.both dir327 dir336))))

#print axioms oriented09
end Counted

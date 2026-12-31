import Counted.Order
import Counted.Shard21

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir451 : Ordered (.single data451) :=
  Ordered.one (by decide +kernel)
theorem dir344 : Ordered (.single data344) :=
  Ordered.one (by decide +kernel)
theorem dir338 : Ordered (.single data338) :=
  Ordered.one (by decide +kernel)
theorem dir185 : Ordered (.single data185) :=
  Ordered.one (by decide +kernel)
theorem dir148 : Ordered (.single data148) :=
  Ordered.one (by decide +kernel)
theorem dir054 : Ordered (.single data054) :=
  Ordered.one (by decide +kernel)
theorem dir147 : Ordered (.single data147) :=
  Ordered.one (by decide +kernel)
theorem dir254 : Ordered (.single data254) :=
  Ordered.one (by decide +kernel)
theorem dir152 : Ordered (.single data152) :=
  Ordered.one (by decide +kernel)
theorem dir104 : Ordered (.single data104) :=
  Ordered.one (by decide +kernel)

theorem oriented21 : Ordered group21 :=
  (Ordered.both (Ordered.both (Ordered.both dir451 dir344) (Ordered.both dir338 (Ordered.both dir185 dir148))) (Ordered.both (Ordered.both dir054 dir147) (Ordered.both dir254 (Ordered.both dir152 dir104))))

#print axioms oriented21
end Counted

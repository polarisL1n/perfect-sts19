import Counted.Order
import Counted.Shard40

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir039 : Ordered (.single data039) :=
  Ordered.one (by decide +kernel)
theorem dir483 : Ordered (.single data483) :=
  Ordered.one (by decide +kernel)
theorem dir428 : Ordered (.single data428) :=
  Ordered.one (by decide +kernel)
theorem dir075 : Ordered (.single data075) :=
  Ordered.one (by decide +kernel)
theorem dir197 : Ordered (.single data197) :=
  Ordered.one (by decide +kernel)
theorem dir008 : Ordered (.single data008) :=
  Ordered.one (by decide +kernel)
theorem dir284 : Ordered (.single data284) :=
  Ordered.one (by decide +kernel)
theorem dir302 : Ordered (.single data302) :=
  Ordered.one (by decide +kernel)
theorem dir295 : Ordered (.single data295) :=
  Ordered.one (by decide +kernel)
theorem dir250 : Ordered (.single data250) :=
  Ordered.one (by decide +kernel)

theorem oriented40 : Ordered group40 :=
  (Ordered.both (Ordered.both (Ordered.both dir039 dir483) (Ordered.both dir428 (Ordered.both dir075 dir197))) (Ordered.both (Ordered.both dir008 dir284) (Ordered.both dir302 (Ordered.both dir295 dir250))))

#print axioms oriented40
end Counted

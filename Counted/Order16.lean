import Counted.Order
import Counted.Shard16

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir166 : Ordered (.single data166) :=
  Ordered.one (by decide +kernel)
theorem dir252 : Ordered (.single data252) :=
  Ordered.one (by decide +kernel)
theorem dir354 : Ordered (.single data354) :=
  Ordered.one (by decide +kernel)
theorem dir435 : Ordered (.single data435) :=
  Ordered.one (by decide +kernel)
theorem dir190 : Ordered (.single data190) :=
  Ordered.one (by decide +kernel)
theorem dir291 : Ordered (.single data291) :=
  Ordered.one (by decide +kernel)
theorem dir115 : Ordered (.single data115) :=
  Ordered.one (by decide +kernel)
theorem dir208 : Ordered (.single data208) :=
  Ordered.one (by decide +kernel)
theorem dir265 : Ordered (.single data265) :=
  Ordered.one (by decide +kernel)
theorem dir083 : Ordered (.single data083) :=
  Ordered.one (by decide +kernel)
theorem dir464 : Ordered (.single data464) :=
  Ordered.one (by decide +kernel)

theorem oriented16 : Ordered group16 :=
  (Ordered.both (Ordered.both (Ordered.both dir166 dir252) (Ordered.both dir354 (Ordered.both dir435 dir190))) (Ordered.both (Ordered.both dir291 (Ordered.both dir115 dir208)) (Ordered.both dir265 (Ordered.both dir083 dir464))))

#print axioms oriented16
end Counted

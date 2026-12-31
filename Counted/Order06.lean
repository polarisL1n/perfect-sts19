import Counted.Order
import Counted.Shard06

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir068 : Ordered (.single data068) :=
  Ordered.one (by decide +kernel)
theorem dir305 : Ordered (.single data305) :=
  Ordered.one (by decide +kernel)
theorem dir394 : Ordered (.single data394) :=
  Ordered.one (by decide +kernel)
theorem dir149 : Ordered (.single data149) :=
  Ordered.one (by decide +kernel)
theorem dir135 : Ordered (.single data135) :=
  Ordered.one (by decide +kernel)
theorem dir036 : Ordered (.single data036) :=
  Ordered.one (by decide +kernel)
theorem dir264 : Ordered (.single data264) :=
  Ordered.one (by decide +kernel)
theorem dir142 : Ordered (.single data142) :=
  Ordered.one (by decide +kernel)
theorem dir276 : Ordered (.single data276) :=
  Ordered.one (by decide +kernel)
theorem dir153 : Ordered (.single data153) :=
  Ordered.one (by decide +kernel)
theorem dir183 : Ordered (.single data183) :=
  Ordered.one (by decide +kernel)

theorem oriented06 : Ordered group06 :=
  (Ordered.both (Ordered.both (Ordered.both dir068 dir305) (Ordered.both dir394 (Ordered.both dir149 dir135))) (Ordered.both (Ordered.both dir036 (Ordered.both dir264 dir142)) (Ordered.both dir276 (Ordered.both dir153 dir183))))

#print axioms oriented06
end Counted

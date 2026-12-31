import Counted.Order
import Counted.Shard36

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir496 : Ordered (.single data496) :=
  Ordered.one (by decide +kernel)
theorem dir404 : Ordered (.single data404) :=
  Ordered.one (by decide +kernel)
theorem dir470 : Ordered (.single data470) :=
  Ordered.one (by decide +kernel)
theorem dir070 : Ordered (.single data070) :=
  Ordered.one (by decide +kernel)
theorem dir205 : Ordered (.single data205) :=
  Ordered.one (by decide +kernel)
theorem dir123 : Ordered (.single data123) :=
  Ordered.one (by decide +kernel)
theorem dir363 : Ordered (.single data363) :=
  Ordered.one (by decide +kernel)
theorem dir062 : Ordered (.single data062) :=
  Ordered.one (by decide +kernel)
theorem dir314 : Ordered (.single data314) :=
  Ordered.one (by decide +kernel)
theorem dir077 : Ordered (.single data077) :=
  Ordered.one (by decide +kernel)

theorem oriented36 : Ordered group36 :=
  (Ordered.both (Ordered.both (Ordered.both dir496 dir404) (Ordered.both dir470 (Ordered.both dir070 dir205))) (Ordered.both (Ordered.both dir123 dir363) (Ordered.both dir062 (Ordered.both dir314 dir077))))

#print axioms oriented36
end Counted

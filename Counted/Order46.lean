import Counted.Order
import Counted.Shard46

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir416 : Ordered (.single data416) :=
  Ordered.one (by decide +kernel)
theorem dir420 : Ordered (.single data420) :=
  Ordered.one (by decide +kernel)
theorem dir421 : Ordered (.single data421) :=
  Ordered.one (by decide +kernel)
theorem dir116 : Ordered (.single data116) :=
  Ordered.one (by decide +kernel)
theorem dir111 : Ordered (.single data111) :=
  Ordered.one (by decide +kernel)
theorem dir160 : Ordered (.single data160) :=
  Ordered.one (by decide +kernel)
theorem dir316 : Ordered (.single data316) :=
  Ordered.one (by decide +kernel)
theorem dir286 : Ordered (.single data286) :=
  Ordered.one (by decide +kernel)
theorem dir493 : Ordered (.single data493) :=
  Ordered.one (by decide +kernel)
theorem dir352 : Ordered (.single data352) :=
  Ordered.one (by decide +kernel)

theorem oriented46 : Ordered group46 :=
  (Ordered.both (Ordered.both (Ordered.both dir416 dir420) (Ordered.both dir421 (Ordered.both dir116 dir111))) (Ordered.both (Ordered.both dir160 dir316) (Ordered.both dir286 (Ordered.both dir493 dir352))))

#print axioms oriented46
end Counted

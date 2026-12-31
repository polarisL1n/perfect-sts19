import Counted.Order
import Counted.Shard22

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir490 : Ordered (.single data490) :=
  Ordered.one (by decide +kernel)
theorem dir497 : Ordered (.single data497) :=
  Ordered.one (by decide +kernel)
theorem dir087 : Ordered (.single data087) :=
  Ordered.one (by decide +kernel)
theorem dir408 : Ordered (.single data408) :=
  Ordered.one (by decide +kernel)
theorem dir275 : Ordered (.single data275) :=
  Ordered.one (by decide +kernel)
theorem dir233 : Ordered (.single data233) :=
  Ordered.one (by decide +kernel)
theorem dir085 : Ordered (.single data085) :=
  Ordered.one (by decide +kernel)
theorem dir494 : Ordered (.single data494) :=
  Ordered.one (by decide +kernel)
theorem dir288 : Ordered (.single data288) :=
  Ordered.one (by decide +kernel)
theorem dir282 : Ordered (.single data282) :=
  Ordered.one (by decide +kernel)

theorem oriented22 : Ordered group22 :=
  (Ordered.both (Ordered.both (Ordered.both dir490 dir497) (Ordered.both dir087 (Ordered.both dir408 dir275))) (Ordered.both (Ordered.both dir233 dir085) (Ordered.both dir494 (Ordered.both dir288 dir282))))

#print axioms oriented22
end Counted

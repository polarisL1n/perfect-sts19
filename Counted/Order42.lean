import Counted.Order
import Counted.Shard42

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir395 : Ordered (.single data395) :=
  Ordered.one (by decide +kernel)
theorem dir298 : Ordered (.single data298) :=
  Ordered.one (by decide +kernel)
theorem dir162 : Ordered (.single data162) :=
  Ordered.one (by decide +kernel)
theorem dir346 : Ordered (.single data346) :=
  Ordered.one (by decide +kernel)
theorem dir328 : Ordered (.single data328) :=
  Ordered.one (by decide +kernel)
theorem dir023 : Ordered (.single data023) :=
  Ordered.one (by decide +kernel)
theorem dir297 : Ordered (.single data297) :=
  Ordered.one (by decide +kernel)
theorem dir387 : Ordered (.single data387) :=
  Ordered.one (by decide +kernel)
theorem dir439 : Ordered (.single data439) :=
  Ordered.one (by decide +kernel)
theorem dir199 : Ordered (.single data199) :=
  Ordered.one (by decide +kernel)

theorem oriented42 : Ordered group42 :=
  (Ordered.both (Ordered.both (Ordered.both dir395 dir298) (Ordered.both dir162 (Ordered.both dir346 dir328))) (Ordered.both (Ordered.both dir023 dir297) (Ordered.both dir387 (Ordered.both dir439 dir199))))

#print axioms oriented42
end Counted

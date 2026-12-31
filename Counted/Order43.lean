import Counted.Order
import Counted.Shard43

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir415 : Ordered (.single data415) :=
  Ordered.one (by decide +kernel)
theorem dir345 : Ordered (.single data345) :=
  Ordered.one (by decide +kernel)
theorem dir433 : Ordered (.single data433) :=
  Ordered.one (by decide +kernel)
theorem dir430 : Ordered (.single data430) :=
  Ordered.one (by decide +kernel)
theorem dir247 : Ordered (.single data247) :=
  Ordered.one (by decide +kernel)
theorem dir259 : Ordered (.single data259) :=
  Ordered.one (by decide +kernel)
theorem dir025 : Ordered (.single data025) :=
  Ordered.one (by decide +kernel)
theorem dir388 : Ordered (.single data388) :=
  Ordered.one (by decide +kernel)
theorem dir158 : Ordered (.single data158) :=
  Ordered.one (by decide +kernel)
theorem dir251 : Ordered (.single data251) :=
  Ordered.one (by decide +kernel)

theorem oriented43 : Ordered group43 :=
  (Ordered.both (Ordered.both (Ordered.both dir415 dir345) (Ordered.both dir433 (Ordered.both dir430 dir247))) (Ordered.both (Ordered.both dir259 dir025) (Ordered.both dir388 (Ordered.both dir158 dir251))))

#print axioms oriented43
end Counted

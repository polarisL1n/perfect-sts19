import Counted.Order
import Counted.Shard07

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir489 : Ordered (.single data489) :=
  Ordered.one (by decide +kernel)
theorem dir319 : Ordered (.single data319) :=
  Ordered.one (by decide +kernel)
theorem dir304 : Ordered (.single data304) :=
  Ordered.one (by decide +kernel)
theorem dir089 : Ordered (.single data089) :=
  Ordered.one (by decide +kernel)
theorem dir186 : Ordered (.single data186) :=
  Ordered.one (by decide +kernel)
theorem dir256 : Ordered (.single data256) :=
  Ordered.one (by decide +kernel)
theorem dir432 : Ordered (.single data432) :=
  Ordered.one (by decide +kernel)
theorem dir175 : Ordered (.single data175) :=
  Ordered.one (by decide +kernel)
theorem dir211 : Ordered (.single data211) :=
  Ordered.one (by decide +kernel)
theorem dir217 : Ordered (.single data217) :=
  Ordered.one (by decide +kernel)
theorem dir485 : Ordered (.single data485) :=
  Ordered.one (by decide +kernel)

theorem oriented07 : Ordered group07 :=
  (Ordered.both (Ordered.both (Ordered.both dir489 dir319) (Ordered.both dir304 (Ordered.both dir089 dir186))) (Ordered.both (Ordered.both dir256 (Ordered.both dir432 dir175)) (Ordered.both dir211 (Ordered.both dir217 dir485))))

#print axioms oriented07
end Counted

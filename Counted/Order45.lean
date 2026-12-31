import Counted.Order
import Counted.Shard45

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir124 : Ordered (.single data124) :=
  Ordered.one (by decide +kernel)
theorem dir310 : Ordered (.single data310) :=
  Ordered.one (by decide +kernel)
theorem dir475 : Ordered (.single data475) :=
  Ordered.one (by decide +kernel)
theorem dir203 : Ordered (.single data203) :=
  Ordered.one (by decide +kernel)
theorem dir445 : Ordered (.single data445) :=
  Ordered.one (by decide +kernel)
theorem dir121 : Ordered (.single data121) :=
  Ordered.one (by decide +kernel)
theorem dir057 : Ordered (.single data057) :=
  Ordered.one (by decide +kernel)
theorem dir484 : Ordered (.single data484) :=
  Ordered.one (by decide +kernel)
theorem dir165 : Ordered (.single data165) :=
  Ordered.one (by decide +kernel)
theorem dir163 : Ordered (.single data163) :=
  Ordered.one (by decide +kernel)

theorem oriented45 : Ordered group45 :=
  (Ordered.both (Ordered.both (Ordered.both dir124 dir310) (Ordered.both dir475 (Ordered.both dir203 dir445))) (Ordered.both (Ordered.both dir121 dir057) (Ordered.both dir484 (Ordered.both dir165 dir163))))

#print axioms oriented45
end Counted

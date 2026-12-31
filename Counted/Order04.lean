import Counted.Order
import Counted.Shard04

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir034 : Ordered (.single data034) :=
  Ordered.one (by decide +kernel)
theorem dir103 : Ordered (.single data103) :=
  Ordered.one (by decide +kernel)
theorem dir337 : Ordered (.single data337) :=
  Ordered.one (by decide +kernel)
theorem dir381 : Ordered (.single data381) :=
  Ordered.one (by decide +kernel)
theorem dir380 : Ordered (.single data380) :=
  Ordered.one (by decide +kernel)
theorem dir084 : Ordered (.single data084) :=
  Ordered.one (by decide +kernel)
theorem dir033 : Ordered (.single data033) :=
  Ordered.one (by decide +kernel)
theorem dir441 : Ordered (.single data441) :=
  Ordered.one (by decide +kernel)
theorem dir113 : Ordered (.single data113) :=
  Ordered.one (by decide +kernel)
theorem dir182 : Ordered (.single data182) :=
  Ordered.one (by decide +kernel)
theorem dir151 : Ordered (.single data151) :=
  Ordered.one (by decide +kernel)

theorem oriented04 : Ordered group04 :=
  (Ordered.both (Ordered.both (Ordered.both dir034 dir103) (Ordered.both dir337 (Ordered.both dir381 dir380))) (Ordered.both (Ordered.both dir084 (Ordered.both dir033 dir441)) (Ordered.both dir113 (Ordered.both dir182 dir151))))

#print axioms oriented04
end Counted

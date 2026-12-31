import Counted.Order
import Counted.Shard14

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir020 : Ordered (.single data020) :=
  Ordered.one (by decide +kernel)
theorem dir403 : Ordered (.single data403) :=
  Ordered.one (by decide +kernel)
theorem dir019 : Ordered (.single data019) :=
  Ordered.one (by decide +kernel)
theorem dir271 : Ordered (.single data271) :=
  Ordered.one (by decide +kernel)
theorem dir357 : Ordered (.single data357) :=
  Ordered.one (by decide +kernel)
theorem dir243 : Ordered (.single data243) :=
  Ordered.one (by decide +kernel)
theorem dir127 : Ordered (.single data127) :=
  Ordered.one (by decide +kernel)
theorem dir114 : Ordered (.single data114) :=
  Ordered.one (by decide +kernel)
theorem dir048 : Ordered (.single data048) :=
  Ordered.one (by decide +kernel)
theorem dir369 : Ordered (.single data369) :=
  Ordered.one (by decide +kernel)
theorem dir269 : Ordered (.single data269) :=
  Ordered.one (by decide +kernel)

theorem oriented14 : Ordered group14 :=
  (Ordered.both (Ordered.both (Ordered.both dir020 dir403) (Ordered.both dir019 (Ordered.both dir271 dir357))) (Ordered.both (Ordered.both dir243 (Ordered.both dir127 dir114)) (Ordered.both dir048 (Ordered.both dir369 dir269))))

#print axioms oriented14
end Counted

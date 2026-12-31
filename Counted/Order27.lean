import Counted.Order
import Counted.Shard27

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir409 : Ordered (.single data409) :=
  Ordered.one (by decide +kernel)
theorem dir133 : Ordered (.single data133) :=
  Ordered.one (by decide +kernel)
theorem dir274 : Ordered (.single data274) :=
  Ordered.one (by decide +kernel)
theorem dir063 : Ordered (.single data063) :=
  Ordered.one (by decide +kernel)
theorem dir232 : Ordered (.single data232) :=
  Ordered.one (by decide +kernel)
theorem dir306 : Ordered (.single data306) :=
  Ordered.one (by decide +kernel)
theorem dir236 : Ordered (.single data236) :=
  Ordered.one (by decide +kernel)
theorem dir334 : Ordered (.single data334) :=
  Ordered.one (by decide +kernel)
theorem dir449 : Ordered (.single data449) :=
  Ordered.one (by decide +kernel)
theorem dir157 : Ordered (.single data157) :=
  Ordered.one (by decide +kernel)

theorem oriented27 : Ordered group27 :=
  (Ordered.both (Ordered.both (Ordered.both dir409 dir133) (Ordered.both dir274 (Ordered.both dir063 dir232))) (Ordered.both (Ordered.both dir306 dir236) (Ordered.both dir334 (Ordered.both dir449 dir157))))

#print axioms oriented27
end Counted

import Counted.Order
import Counted.Shard01

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir311 : Ordered (.single data311) :=
  Ordered.one (by decide +kernel)
theorem dir372 : Ordered (.single data372) :=
  Ordered.one (by decide +kernel)
theorem dir356 : Ordered (.single data356) :=
  Ordered.one (by decide +kernel)
theorem dir492 : Ordered (.single data492) :=
  Ordered.one (by decide +kernel)
theorem dir444 : Ordered (.single data444) :=
  Ordered.one (by decide +kernel)
theorem dir333 : Ordered (.single data333) :=
  Ordered.one (by decide +kernel)
theorem dir105 : Ordered (.single data105) :=
  Ordered.one (by decide +kernel)
theorem dir201 : Ordered (.single data201) :=
  Ordered.one (by decide +kernel)
theorem dir144 : Ordered (.single data144) :=
  Ordered.one (by decide +kernel)
theorem dir218 : Ordered (.single data218) :=
  Ordered.one (by decide +kernel)
theorem dir230 : Ordered (.single data230) :=
  Ordered.one (by decide +kernel)

theorem oriented01 : Ordered group01 :=
  (Ordered.both (Ordered.both (Ordered.both dir311 dir372) (Ordered.both dir356 (Ordered.both dir492 dir444))) (Ordered.both (Ordered.both dir333 (Ordered.both dir105 dir201)) (Ordered.both dir144 (Ordered.both dir218 dir230))))

#print axioms oriented01
end Counted

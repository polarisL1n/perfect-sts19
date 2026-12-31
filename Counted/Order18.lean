import Counted.Order
import Counted.Shard18

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir001 : Ordered (.single data001) :=
  Ordered.one (by decide +kernel)
theorem dir307 : Ordered (.single data307) :=
  Ordered.one (by decide +kernel)
theorem dir031 : Ordered (.single data031) :=
  Ordered.one (by decide +kernel)
theorem dir482 : Ordered (.single data482) :=
  Ordered.one (by decide +kernel)
theorem dir442 : Ordered (.single data442) :=
  Ordered.one (by decide +kernel)
theorem dir235 : Ordered (.single data235) :=
  Ordered.one (by decide +kernel)
theorem dir339 : Ordered (.single data339) :=
  Ordered.one (by decide +kernel)
theorem dir229 : Ordered (.single data229) :=
  Ordered.one (by decide +kernel)
theorem dir146 : Ordered (.single data146) :=
  Ordered.one (by decide +kernel)
theorem dir353 : Ordered (.single data353) :=
  Ordered.one (by decide +kernel)

theorem oriented18 : Ordered group18 :=
  (Ordered.both (Ordered.both (Ordered.both dir001 dir307) (Ordered.both dir031 (Ordered.both dir482 dir442))) (Ordered.both (Ordered.both dir235 dir339) (Ordered.both dir229 (Ordered.both dir146 dir353))))

#print axioms oriented18
end Counted

import Counted.Order
import Counted.Shard30

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir098 : Ordered (.single data098) :=
  Ordered.one (by decide +kernel)
theorem dir013 : Ordered (.single data013) :=
  Ordered.one (by decide +kernel)
theorem dir095 : Ordered (.single data095) :=
  Ordered.one (by decide +kernel)
theorem dir003 : Ordered (.single data003) :=
  Ordered.one (by decide +kernel)
theorem dir257 : Ordered (.single data257) :=
  Ordered.one (by decide +kernel)
theorem dir348 : Ordered (.single data348) :=
  Ordered.one (by decide +kernel)
theorem dir287 : Ordered (.single data287) :=
  Ordered.one (by decide +kernel)
theorem dir349 : Ordered (.single data349) :=
  Ordered.one (by decide +kernel)
theorem dir231 : Ordered (.single data231) :=
  Ordered.one (by decide +kernel)
theorem dir324 : Ordered (.single data324) :=
  Ordered.one (by decide +kernel)

theorem oriented30 : Ordered group30 :=
  (Ordered.both (Ordered.both (Ordered.both dir098 dir013) (Ordered.both dir095 (Ordered.both dir003 dir257))) (Ordered.both (Ordered.both dir348 dir287) (Ordered.both dir349 (Ordered.both dir231 dir324))))

#print axioms oriented30
end Counted

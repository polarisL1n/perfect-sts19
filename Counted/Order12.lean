import Counted.Order
import Counted.Shard12

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir018 : Ordered (.single data018) :=
  Ordered.one (by decide +kernel)
theorem dir468 : Ordered (.single data468) :=
  Ordered.one (by decide +kernel)
theorem dir091 : Ordered (.single data091) :=
  Ordered.one (by decide +kernel)
theorem dir425 : Ordered (.single data425) :=
  Ordered.one (by decide +kernel)
theorem dir015 : Ordered (.single data015) :=
  Ordered.one (by decide +kernel)
theorem dir007 : Ordered (.single data007) :=
  Ordered.one (by decide +kernel)
theorem dir340 : Ordered (.single data340) :=
  Ordered.one (by decide +kernel)
theorem dir053 : Ordered (.single data053) :=
  Ordered.one (by decide +kernel)
theorem dir296 : Ordered (.single data296) :=
  Ordered.one (by decide +kernel)
theorem dir145 : Ordered (.single data145) :=
  Ordered.one (by decide +kernel)
theorem dir056 : Ordered (.single data056) :=
  Ordered.one (by decide +kernel)

theorem oriented12 : Ordered group12 :=
  (Ordered.both (Ordered.both (Ordered.both dir018 dir468) (Ordered.both dir091 (Ordered.both dir425 dir015))) (Ordered.both (Ordered.both dir007 (Ordered.both dir340 dir053)) (Ordered.both dir296 (Ordered.both dir145 dir056))))

#print axioms oriented12
end Counted

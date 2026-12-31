import Counted.Order
import Counted.Shard15

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir491 : Ordered (.single data491) :=
  Ordered.one (by decide +kernel)
theorem dir058 : Ordered (.single data058) :=
  Ordered.one (by decide +kernel)
theorem dir194 : Ordered (.single data194) :=
  Ordered.one (by decide +kernel)
theorem dir171 : Ordered (.single data171) :=
  Ordered.one (by decide +kernel)
theorem dir368 : Ordered (.single data368) :=
  Ordered.one (by decide +kernel)
theorem dir139 : Ordered (.single data139) :=
  Ordered.one (by decide +kernel)
theorem dir410 : Ordered (.single data410) :=
  Ordered.one (by decide +kernel)
theorem dir172 : Ordered (.single data172) :=
  Ordered.one (by decide +kernel)
theorem dir174 : Ordered (.single data174) :=
  Ordered.one (by decide +kernel)
theorem dir224 : Ordered (.single data224) :=
  Ordered.one (by decide +kernel)
theorem dir226 : Ordered (.single data226) :=
  Ordered.one (by decide +kernel)

theorem oriented15 : Ordered group15 :=
  (Ordered.both (Ordered.both (Ordered.both dir491 dir058) (Ordered.both dir194 (Ordered.both dir171 dir368))) (Ordered.both (Ordered.both dir139 (Ordered.both dir410 dir172)) (Ordered.both dir174 (Ordered.both dir224 dir226))))

#print axioms oriented15
end Counted

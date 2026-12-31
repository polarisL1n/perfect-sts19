import Counted.Order
import Counted.Shard28

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir112 : Ordered (.single data112) :=
  Ordered.one (by decide +kernel)
theorem dir010 : Ordered (.single data010) :=
  Ordered.one (by decide +kernel)
theorem dir418 : Ordered (.single data418) :=
  Ordered.one (by decide +kernel)
theorem dir079 : Ordered (.single data079) :=
  Ordered.one (by decide +kernel)
theorem dir313 : Ordered (.single data313) :=
  Ordered.one (by decide +kernel)
theorem dir043 : Ordered (.single data043) :=
  Ordered.one (by decide +kernel)
theorem dir355 : Ordered (.single data355) :=
  Ordered.one (by decide +kernel)
theorem dir027 : Ordered (.single data027) :=
  Ordered.one (by decide +kernel)
theorem dir303 : Ordered (.single data303) :=
  Ordered.one (by decide +kernel)
theorem dir009 : Ordered (.single data009) :=
  Ordered.one (by decide +kernel)

theorem oriented28 : Ordered group28 :=
  (Ordered.both (Ordered.both (Ordered.both dir112 dir010) (Ordered.both dir418 (Ordered.both dir079 dir313))) (Ordered.both (Ordered.both dir043 dir355) (Ordered.both dir027 (Ordered.both dir303 dir009))))

#print axioms oriented28
end Counted

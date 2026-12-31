import Counted.Order
import Counted.Shard19

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir011 : Ordered (.single data011) :=
  Ordered.one (by decide +kernel)
theorem dir335 : Ordered (.single data335) :=
  Ordered.one (by decide +kernel)
theorem dir317 : Ordered (.single data317) :=
  Ordered.one (by decide +kernel)
theorem dir225 : Ordered (.single data225) :=
  Ordered.one (by decide +kernel)
theorem dir108 : Ordered (.single data108) :=
  Ordered.one (by decide +kernel)
theorem dir187 : Ordered (.single data187) :=
  Ordered.one (by decide +kernel)
theorem dir050 : Ordered (.single data050) :=
  Ordered.one (by decide +kernel)
theorem dir223 : Ordered (.single data223) :=
  Ordered.one (by decide +kernel)
theorem dir365 : Ordered (.single data365) :=
  Ordered.one (by decide +kernel)
theorem dir263 : Ordered (.single data263) :=
  Ordered.one (by decide +kernel)

theorem oriented19 : Ordered group19 :=
  (Ordered.both (Ordered.both (Ordered.both dir011 dir335) (Ordered.both dir317 (Ordered.both dir225 dir108))) (Ordered.both (Ordered.both dir187 dir050) (Ordered.both dir223 (Ordered.both dir365 dir263))))

#print axioms oriented19
end Counted

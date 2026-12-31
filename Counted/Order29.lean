import Counted.Order
import Counted.Shard29

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir389 : Ordered (.single data389) :=
  Ordered.one (by decide +kernel)
theorem dir110 : Ordered (.single data110) :=
  Ordered.one (by decide +kernel)
theorem dir049 : Ordered (.single data049) :=
  Ordered.one (by decide +kernel)
theorem dir220 : Ordered (.single data220) :=
  Ordered.one (by decide +kernel)
theorem dir457 : Ordered (.single data457) :=
  Ordered.one (by decide +kernel)
theorem dir169 : Ordered (.single data169) :=
  Ordered.one (by decide +kernel)
theorem dir290 : Ordered (.single data290) :=
  Ordered.one (by decide +kernel)
theorem dir331 : Ordered (.single data331) :=
  Ordered.one (by decide +kernel)
theorem dir090 : Ordered (.single data090) :=
  Ordered.one (by decide +kernel)
theorem dir179 : Ordered (.single data179) :=
  Ordered.one (by decide +kernel)

theorem oriented29 : Ordered group29 :=
  (Ordered.both (Ordered.both (Ordered.both dir389 dir110) (Ordered.both dir049 (Ordered.both dir220 dir457))) (Ordered.both (Ordered.both dir169 dir290) (Ordered.both dir331 (Ordered.both dir090 dir179))))

#print axioms oriented29
end Counted

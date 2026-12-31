import Counted.Order
import Counted.Shard08

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir402 : Ordered (.single data402) :=
  Ordered.one (by decide +kernel)
theorem dir167 : Ordered (.single data167) :=
  Ordered.one (by decide +kernel)
theorem dir479 : Ordered (.single data479) :=
  Ordered.one (by decide +kernel)
theorem dir138 : Ordered (.single data138) :=
  Ordered.one (by decide +kernel)
theorem dir209 : Ordered (.single data209) :=
  Ordered.one (by decide +kernel)
theorem dir168 : Ordered (.single data168) :=
  Ordered.one (by decide +kernel)
theorem dir150 : Ordered (.single data150) :=
  Ordered.one (by decide +kernel)
theorem dir459 : Ordered (.single data459) :=
  Ordered.one (by decide +kernel)
theorem dir198 : Ordered (.single data198) :=
  Ordered.one (by decide +kernel)
theorem dir072 : Ordered (.single data072) :=
  Ordered.one (by decide +kernel)
theorem dir192 : Ordered (.single data192) :=
  Ordered.one (by decide +kernel)

theorem oriented08 : Ordered group08 :=
  (Ordered.both (Ordered.both (Ordered.both dir402 dir167) (Ordered.both dir479 (Ordered.both dir138 dir209))) (Ordered.both (Ordered.both dir168 (Ordered.both dir150 dir459)) (Ordered.both dir198 (Ordered.both dir072 dir192))))

#print axioms oriented08
end Counted

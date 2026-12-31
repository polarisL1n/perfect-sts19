import Counted.Order
import Counted.Shard26

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir486 : Ordered (.single data486) :=
  Ordered.one (by decide +kernel)
theorem dir044 : Ordered (.single data044) :=
  Ordered.one (by decide +kernel)
theorem dir359 : Ordered (.single data359) :=
  Ordered.one (by decide +kernel)
theorem dir401 : Ordered (.single data401) :=
  Ordered.one (by decide +kernel)
theorem dir184 : Ordered (.single data184) :=
  Ordered.one (by decide +kernel)
theorem dir159 : Ordered (.single data159) :=
  Ordered.one (by decide +kernel)
theorem dir370 : Ordered (.single data370) :=
  Ordered.one (by decide +kernel)
theorem dir474 : Ordered (.single data474) :=
  Ordered.one (by decide +kernel)
theorem dir200 : Ordered (.single data200) :=
  Ordered.one (by decide +kernel)
theorem dir164 : Ordered (.single data164) :=
  Ordered.one (by decide +kernel)

theorem oriented26 : Ordered group26 :=
  (Ordered.both (Ordered.both (Ordered.both dir486 dir044) (Ordered.both dir359 (Ordered.both dir401 dir184))) (Ordered.both (Ordered.both dir159 dir370) (Ordered.both dir474 (Ordered.both dir200 dir164))))

#print axioms oriented26
end Counted

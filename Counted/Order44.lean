import Counted.Order
import Counted.Shard44

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir129 : Ordered (.single data129) :=
  Ordered.one (by decide +kernel)
theorem dir137 : Ordered (.single data137) :=
  Ordered.one (by decide +kernel)
theorem dir140 : Ordered (.single data140) :=
  Ordered.one (by decide +kernel)
theorem dir452 : Ordered (.single data452) :=
  Ordered.one (by decide +kernel)
theorem dir419 : Ordered (.single data419) :=
  Ordered.one (by decide +kernel)
theorem dir061 : Ordered (.single data061) :=
  Ordered.one (by decide +kernel)
theorem dir237 : Ordered (.single data237) :=
  Ordered.one (by decide +kernel)
theorem dir443 : Ordered (.single data443) :=
  Ordered.one (by decide +kernel)
theorem dir294 : Ordered (.single data294) :=
  Ordered.one (by decide +kernel)
theorem dir024 : Ordered (.single data024) :=
  Ordered.one (by decide +kernel)

theorem oriented44 : Ordered group44 :=
  (Ordered.both (Ordered.both (Ordered.both dir129 dir137) (Ordered.both dir140 (Ordered.both dir452 dir419))) (Ordered.both (Ordered.both dir061 dir237) (Ordered.both dir443 (Ordered.both dir294 dir024))))

#print axioms oriented44
end Counted

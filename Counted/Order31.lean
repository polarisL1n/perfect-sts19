import Counted.Order
import Counted.Shard31

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir047 : Ordered (.single data047) :=
  Ordered.one (by decide +kernel)
theorem dir478 : Ordered (.single data478) :=
  Ordered.one (by decide +kernel)
theorem dir347 : Ordered (.single data347) :=
  Ordered.one (by decide +kernel)
theorem dir272 : Ordered (.single data272) :=
  Ordered.one (by decide +kernel)
theorem dir002 : Ordered (.single data002) :=
  Ordered.one (by decide +kernel)
theorem dir382 : Ordered (.single data382) :=
  Ordered.one (by decide +kernel)
theorem dir032 : Ordered (.single data032) :=
  Ordered.one (by decide +kernel)
theorem dir173 : Ordered (.single data173) :=
  Ordered.one (by decide +kernel)
theorem dir268 : Ordered (.single data268) :=
  Ordered.one (by decide +kernel)
theorem dir086 : Ordered (.single data086) :=
  Ordered.one (by decide +kernel)

theorem oriented31 : Ordered group31 :=
  (Ordered.both (Ordered.both (Ordered.both dir047 dir478) (Ordered.both dir347 (Ordered.both dir272 dir002))) (Ordered.both (Ordered.both dir382 dir032) (Ordered.both dir173 (Ordered.both dir268 dir086))))

#print axioms oriented31
end Counted

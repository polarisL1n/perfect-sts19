import Counted.Order
import Counted.Shard41

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir004 : Ordered (.single data004) :=
  Ordered.one (by decide +kernel)
theorem dir322 : Ordered (.single data322) :=
  Ordered.one (by decide +kernel)
theorem dir244 : Ordered (.single data244) :=
  Ordered.one (by decide +kernel)
theorem dir122 : Ordered (.single data122) :=
  Ordered.one (by decide +kernel)
theorem dir073 : Ordered (.single data073) :=
  Ordered.one (by decide +kernel)
theorem dir273 : Ordered (.single data273) :=
  Ordered.one (by decide +kernel)
theorem dir323 : Ordered (.single data323) :=
  Ordered.one (by decide +kernel)
theorem dir191 : Ordered (.single data191) :=
  Ordered.one (by decide +kernel)
theorem dir437 : Ordered (.single data437) :=
  Ordered.one (by decide +kernel)
theorem dir330 : Ordered (.single data330) :=
  Ordered.one (by decide +kernel)

theorem oriented41 : Ordered group41 :=
  (Ordered.both (Ordered.both (Ordered.both dir004 dir322) (Ordered.both dir244 (Ordered.both dir122 dir073))) (Ordered.both (Ordered.both dir273 dir323) (Ordered.both dir191 (Ordered.both dir437 dir330))))

#print axioms oriented41
end Counted

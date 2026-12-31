import Counted.Order
import Counted.Shard02

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir000 : Ordered (.single data000) :=
  Ordered.one (by decide +kernel)
theorem dir096 : Ordered (.single data096) :=
  Ordered.one (by decide +kernel)
theorem dir396 : Ordered (.single data396) :=
  Ordered.one (by decide +kernel)
theorem dir120 : Ordered (.single data120) :=
  Ordered.one (by decide +kernel)
theorem dir280 : Ordered (.single data280) :=
  Ordered.one (by decide +kernel)
theorem dir258 : Ordered (.single data258) :=
  Ordered.one (by decide +kernel)
theorem dir383 : Ordered (.single data383) :=
  Ordered.one (by decide +kernel)
theorem dir462 : Ordered (.single data462) :=
  Ordered.one (by decide +kernel)
theorem dir364 : Ordered (.single data364) :=
  Ordered.one (by decide +kernel)
theorem dir193 : Ordered (.single data193) :=
  Ordered.one (by decide +kernel)
theorem dir189 : Ordered (.single data189) :=
  Ordered.one (by decide +kernel)

theorem oriented02 : Ordered group02 :=
  (Ordered.both (Ordered.both (Ordered.both dir000 dir096) (Ordered.both dir396 (Ordered.both dir120 dir280))) (Ordered.both (Ordered.both dir258 (Ordered.both dir383 dir462)) (Ordered.both dir364 (Ordered.both dir193 dir189))))

#print axioms oriented02
end Counted

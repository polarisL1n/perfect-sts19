import Counted.Order
import Counted.Shard33

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir021 : Ordered (.single data021) :=
  Ordered.one (by decide +kernel)
theorem dir393 : Ordered (.single data393) :=
  Ordered.one (by decide +kernel)
theorem dir170 : Ordered (.single data170) :=
  Ordered.one (by decide +kernel)
theorem dir219 : Ordered (.single data219) :=
  Ordered.one (by decide +kernel)
theorem dir035 : Ordered (.single data035) :=
  Ordered.one (by decide +kernel)
theorem dir332 : Ordered (.single data332) :=
  Ordered.one (by decide +kernel)
theorem dir040 : Ordered (.single data040) :=
  Ordered.one (by decide +kernel)
theorem dir204 : Ordered (.single data204) :=
  Ordered.one (by decide +kernel)
theorem dir239 : Ordered (.single data239) :=
  Ordered.one (by decide +kernel)
theorem dir080 : Ordered (.single data080) :=
  Ordered.one (by decide +kernel)

theorem oriented33 : Ordered group33 :=
  (Ordered.both (Ordered.both (Ordered.both dir021 dir393) (Ordered.both dir170 (Ordered.both dir219 dir035))) (Ordered.both (Ordered.both dir332 dir040) (Ordered.both dir204 (Ordered.both dir239 dir080))))

#print axioms oriented33
end Counted

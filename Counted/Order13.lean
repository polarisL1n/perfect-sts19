import Counted.Order
import Counted.Shard13

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir130 : Ordered (.single data130) :=
  Ordered.one (by decide +kernel)
theorem dir094 : Ordered (.single data094) :=
  Ordered.one (by decide +kernel)
theorem dir412 : Ordered (.single data412) :=
  Ordered.one (by decide +kernel)
theorem dir078 : Ordered (.single data078) :=
  Ordered.one (by decide +kernel)
theorem dir281 : Ordered (.single data281) :=
  Ordered.one (by decide +kernel)
theorem dir109 : Ordered (.single data109) :=
  Ordered.one (by decide +kernel)
theorem dir241 : Ordered (.single data241) :=
  Ordered.one (by decide +kernel)
theorem dir293 : Ordered (.single data293) :=
  Ordered.one (by decide +kernel)
theorem dir155 : Ordered (.single data155) :=
  Ordered.one (by decide +kernel)
theorem dir206 : Ordered (.single data206) :=
  Ordered.one (by decide +kernel)
theorem dir106 : Ordered (.single data106) :=
  Ordered.one (by decide +kernel)

theorem oriented13 : Ordered group13 :=
  (Ordered.both (Ordered.both (Ordered.both dir130 dir094) (Ordered.both dir412 (Ordered.both dir078 dir281))) (Ordered.both (Ordered.both dir109 (Ordered.both dir241 dir293)) (Ordered.both dir155 (Ordered.both dir206 dir106))))

#print axioms oriented13
end Counted

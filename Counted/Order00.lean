import Counted.Order
import Counted.Shard00

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem dir125 : Ordered (.single data125) :=
  Ordered.one (by decide +kernel)
theorem dir343 : Ordered (.single data343) :=
  Ordered.one (by decide +kernel)
theorem dir466 : Ordered (.single data466) :=
  Ordered.one (by decide +kernel)
theorem dir006 : Ordered (.single data006) :=
  Ordered.one (by decide +kernel)
theorem dir156 : Ordered (.single data156) :=
  Ordered.one (by decide +kernel)
theorem dir463 : Ordered (.single data463) :=
  Ordered.one (by decide +kernel)
theorem dir195 : Ordered (.single data195) :=
  Ordered.one (by decide +kernel)
theorem dir386 : Ordered (.single data386) :=
  Ordered.one (by decide +kernel)
theorem dir477 : Ordered (.single data477) :=
  Ordered.one (by decide +kernel)
theorem dir373 : Ordered (.single data373) :=
  Ordered.one (by decide +kernel)
theorem dir227 : Ordered (.single data227) :=
  Ordered.one (by decide +kernel)

theorem oriented00 : Ordered group00 :=
  (Ordered.both (Ordered.both (Ordered.both dir125 dir343) (Ordered.both dir466 (Ordered.both dir006 dir156))) (Ordered.both (Ordered.both dir463 (Ordered.both dir195 dir386)) (Ordered.both dir477 (Ordered.both dir373 dir227))))

#print axioms oriented00
end Counted

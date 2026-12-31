import Counted.Archive
import Counted.Bins00
import Counted.Bins01
import Counted.Bins02
import Counted.Bins03
import Counted.Bins04
import Counted.Bins05
import Counted.Bins06
import Counted.Bins07
import Counted.Bins08
import Counted.Bins09
import Counted.Bins10
import Counted.Bins11
import Counted.Bins12
import Counted.Bins13
import Counted.Bins14
import Counted.Bins15
import Counted.Bins16
import Counted.Bins17
import Counted.Bins18
import Counted.Bins19
import Counted.Bins20
import Counted.Bins21
import Counted.Bins22
import Counted.Bins23
import Counted.Bins24
import Counted.Bins25
import Counted.Bins26
import Counted.Bins27
import Counted.Bins28
import Counted.Bins29
import Counted.Bins30
import Counted.Bins31
import Counted.Bins32
import Counted.Bins33
import Counted.Bins34
import Counted.Bins35
import Counted.Bins36
import Counted.Bins37
import Counted.Bins38
import Counted.Bins39
import Counted.Bins40
import Counted.Bins41
import Counted.Bins42
import Counted.Bins43
import Counted.Bins44
import Counted.Bins45
import Counted.Bins46
import Counted.Bins47

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem archive_bins : Small.Done archive 0xb00000000008000028001e2000000000010000080006400000800070000384019dc0000000000200000c00058000004000a600014c0163b00001c0006200019c0080a0002640106a004900285170000000000300001000078000008000550001c40166c000010000730002d80107a000154007cf004bfc2922c000024000b20001d800ef500017c010240020342810500079c017e5005a3428fc1005c34281670a9574eb1e0 :=
  (Small.Done.pair (Small.Done.pair (Small.Done.pair (Small.Done.pair (Small.Done.pair bins00 (Small.Done.pair bins01 bins02)) (Small.Done.pair bins03 (Small.Done.pair bins04 bins05))) (Small.Done.pair (Small.Done.pair bins06 (Small.Done.pair bins07 bins08)) (Small.Done.pair bins09 (Small.Done.pair bins10 bins11)))) (Small.Done.pair (Small.Done.pair (Small.Done.pair bins12 (Small.Done.pair bins13 bins14)) (Small.Done.pair bins15 (Small.Done.pair bins16 bins17))) (Small.Done.pair (Small.Done.pair bins18 (Small.Done.pair bins19 bins20)) (Small.Done.pair bins21 (Small.Done.pair bins22 bins23))))) (Small.Done.pair (Small.Done.pair (Small.Done.pair (Small.Done.pair bins24 (Small.Done.pair bins25 bins26)) (Small.Done.pair bins27 (Small.Done.pair bins28 bins29))) (Small.Done.pair (Small.Done.pair bins30 (Small.Done.pair bins31 bins32)) (Small.Done.pair bins33 (Small.Done.pair bins34 bins35)))) (Small.Done.pair (Small.Done.pair (Small.Done.pair bins36 (Small.Done.pair bins37 bins38)) (Small.Done.pair bins39 (Small.Done.pair bins40 bins41))) (Small.Done.pair (Small.Done.pair bins42 (Small.Done.pair bins43 bins44)) (Small.Done.pair bins45 (Small.Done.pair bins46 bins47))))))

#print axioms archive_bins
end Counted

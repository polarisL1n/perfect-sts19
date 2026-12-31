import Counted.Archive
import Counted.Order00
import Counted.Order01
import Counted.Order02
import Counted.Order03
import Counted.Order04
import Counted.Order05
import Counted.Order06
import Counted.Order07
import Counted.Order08
import Counted.Order09
import Counted.Order10
import Counted.Order11
import Counted.Order12
import Counted.Order13
import Counted.Order14
import Counted.Order15
import Counted.Order16
import Counted.Order17
import Counted.Order18
import Counted.Order19
import Counted.Order20
import Counted.Order21
import Counted.Order22
import Counted.Order23
import Counted.Order24
import Counted.Order25
import Counted.Order26
import Counted.Order27
import Counted.Order28
import Counted.Order29
import Counted.Order30
import Counted.Order31
import Counted.Order32
import Counted.Order33
import Counted.Order34
import Counted.Order35
import Counted.Order36
import Counted.Order37
import Counted.Order38
import Counted.Order39
import Counted.Order40
import Counted.Order41
import Counted.Order42
import Counted.Order43
import Counted.Order44
import Counted.Order45
import Counted.Order46
import Counted.Order47

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

theorem archive_order : Ordered archive :=
  (Ordered.both (Ordered.both (Ordered.both (Ordered.both (Ordered.both oriented00 (Ordered.both oriented01 oriented02)) (Ordered.both oriented03 (Ordered.both oriented04 oriented05))) (Ordered.both (Ordered.both oriented06 (Ordered.both oriented07 oriented08)) (Ordered.both oriented09 (Ordered.both oriented10 oriented11)))) (Ordered.both (Ordered.both (Ordered.both oriented12 (Ordered.both oriented13 oriented14)) (Ordered.both oriented15 (Ordered.both oriented16 oriented17))) (Ordered.both (Ordered.both oriented18 (Ordered.both oriented19 oriented20)) (Ordered.both oriented21 (Ordered.both oriented22 oriented23))))) (Ordered.both (Ordered.both (Ordered.both (Ordered.both oriented24 (Ordered.both oriented25 oriented26)) (Ordered.both oriented27 (Ordered.both oriented28 oriented29))) (Ordered.both (Ordered.both oriented30 (Ordered.both oriented31 oriented32)) (Ordered.both oriented33 (Ordered.both oriented34 oriented35)))) (Ordered.both (Ordered.both (Ordered.both oriented36 (Ordered.both oriented37 oriented38)) (Ordered.both oriented39 (Ordered.both oriented40 oriented41))) (Ordered.both (Ordered.both oriented42 (Ordered.both oriented43 oriented44)) (Ordered.both oriented45 (Ordered.both oriented46 oriented47))))))

#print axioms archive_order
end Counted

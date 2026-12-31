import Alias29PortNumbers
import Alias29PortAll
import Alias29PortNode
import Alias29Fees
namespace Alias29.Shortage
open ShrincsGolfCandidate.Match
open Alias29.SearchCost
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option maxHeartbeats 4000000
def fromShape : Shape → Shp
 | .tip r => .tip r
 | .node b n l r => .join b n (fromShape l) (fromShape r)
def target (i : ℕ) := if i < 3 then Alt131.mT i else if i = 3 then 1 else Alt131.mF
def tr (i : ℕ) := match shape i (Cycles.h i) 0 0 with
 | .tip r => Shp.tip r
 | .node b _ l r => Shp.join b (target i) (fromShape l) (fromShape r)
end Alias29.Shortage

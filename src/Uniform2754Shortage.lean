import Alias29PortNumbers
import Alias29PortNode
namespace Uniform2754.Shortage
open ShrincsGolfCandidate.Match
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 100000000
def profile (u : ℕ) : List (ℕ × ℕ) :=
 [(7,9667),(9,2319),(9,1183)] ++
  if u = 16 then [(8,616),(0,25),(0,5)]
  else if u = 32 then [(4,162),(8,274),(0,17),(0,5)]
  else [(4,162),(4,77),(8,211),(0,15),(0,5)]
end Uniform2754.Shortage

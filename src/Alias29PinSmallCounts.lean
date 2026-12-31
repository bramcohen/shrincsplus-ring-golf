import Alias29CoverAlias
import Alias29CoverTrail
import Alias29CoverComplete
import Alias29CoverTiles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
def smallCount (m : ℕ) := match m with
 | 1 | 2 => 1
 | 3 => 3
 | 4 => 8
 | _ => 0
end Short2755.Primary.RootGame.Alias29.Reentry.Cover

import PathSum
import Allocation
namespace Short2755.Primary.Shared
set_option maxHeartbeats 4000000
structure Growth where
 direct : Path
 extra : Path
def Growth.full (a : Growth) : Path := ⟨a.direct.value + a.extra.value, add_nonneg a.direct.pos a.extra.pos⟩
end Short2755.Primary.Shared

import ShrinkSmallPlane2752
open Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
set_option maxHeartbeats 90000000
namespace Uniform2754.Small.Packed.Dense.S4
set_option maxRecDepth 24000
private def rows : List (List Nat) := eval% (planeRows 16 2 10 12)
def data (x y : ℕ) : ℕ := (rows.getD x []).getD y 0
end Uniform2754.Small.Packed.Dense.S4

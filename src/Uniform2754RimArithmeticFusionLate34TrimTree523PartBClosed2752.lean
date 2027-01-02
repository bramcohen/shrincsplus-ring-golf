import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticScaleAdaptiveCompact523
import Uniform2754RimArithmeticFusionDepotLate34Closed2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree523PartB
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def shifts : List Nat := [0,0,1,1,0,1,1,0,0,0,0,0,0,0,1,1,0,1,1,0,1,1,0,1,1,0,1,1,0,1,1,0,1,1,2,2,1,2,2,1,0,0,2,2,1,2,2,1,3,2,2,1,3,2,2,1,1,1,0,1,1,0,2,2,1,2,2,1,0,0,2,2,0,2,2,0,0,0,3,2,2,1,3,2,2,1,1,1,0,1,1,0,3,1,1,0,3,1,1,0,1,1,0,1,1,0,2,2,2,2,2,2,2,2,2,2,3,3,2,3,3,2,3,2,2,2,3,2,2,2,3,3,2,3,3,2,0,0,1,1,0,1,1,0,0,0,0,0,0,0,1,1,0,1,1,0,1,1,0,1,1,0,1,1,0,1,1,0,3,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,4,3,3,3,4,3,3,3,3,3,2,3,3,2,3,2,2,2,3,2,2,2,3,3,2,3,3,2,1,1,2,2,1,2,2,1,0,0,2,2,1,2,2,1,3,2,2,1,3,2,2,1,1,1,0,1,1,0,2,2,1,2,2,1,0,0,2,2,0,2,2,0,0,0,3,2,2,1,3,2,2,1,1,1,0,1,1,0,3,1,1,0,3,1,1,0,1,1,0,1,1,0]

private theorem c128 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop 128).take 16) ((shifts.drop 128).take 16) = true := by decide +kernel
private theorem c144 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop 144).take 16) ((shifts.drop 144).take 16) = true := by decide +kernel
private theorem c160 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop 160).take 16) ((shifts.drop 160).take 16) = true := by decide +kernel
private theorem c176 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop 176).take 16) ((shifts.drop 176).take 16) = true := by decide +kernel
private theorem c192 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop 192).take 16) ((shifts.drop 192).take 16) = true := by decide +kernel
private theorem c208 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop 208).take 16) ((shifts.drop 208).take 16) = true := by decide +kernel
private theorem c224 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop 224).take 16) ((shifts.drop 224).take 16) = true := by decide +kernel
private theorem c240 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop 240).take 16) ((shifts.drop 240).take 16) = true := by decide +kernel
private theorem c256 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop 256).take 16) ((shifts.drop 256).take 16) = true := by decide +kernel
private theorem c272 : Direct.passZip n w 56 Depot.table (Adaptive.Support523.routes.drop 272) (shifts.drop 272) = true := by decide +kernel

theorem passTail : Direct.passZip n w 56 Depot.table (Adaptive.Support523.routes.drop 128) (shifts.drop 128) = true :=
  (Direct.passZip_drop_split Adaptive.Support523.routes shifts 128 16 c128 (Direct.passZip_drop_split Adaptive.Support523.routes shifts 144 16 c144 (Direct.passZip_drop_split Adaptive.Support523.routes shifts 160 16 c160 (Direct.passZip_drop_split Adaptive.Support523.routes shifts 176 16 c176 (Direct.passZip_drop_split Adaptive.Support523.routes shifts 192 16 c192 (Direct.passZip_drop_split Adaptive.Support523.routes shifts 208 16 c208 (Direct.passZip_drop_split Adaptive.Support523.routes shifts 224 16 c224 (Direct.passZip_drop_split Adaptive.Support523.routes shifts 240 16 c240 (Direct.passZip_drop_split Adaptive.Support523.routes shifts 256 16 c256 c272)))))))))

#print axioms passTail
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree523PartB

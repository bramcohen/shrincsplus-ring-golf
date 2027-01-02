import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticScaleAdaptiveCompact501
import Uniform2754RimArithmeticFusionDepotLate34Closed2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree501PartB
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def shifts : List Nat := [0,0,1,1,0,1,1,0,1,1,2,2,1,2,2,1,0,0,2,2,1,2,2,1,3,2,2,1,3,2,2,1,1,1,0,1,1,0,0,0,1,1,0,1,1,0,1,1,2,2,1,2,2,1,0,0,2,2,1,2,2,1,3,2,2,1,3,2,2,1,1,1,0,1,1,0,1,1,2,2,1,2,2,1,2,2,2,2,2,2,1,1,4,4,2,4,4,2,3,2,2,3,2,2,2,2,1,2,2,1,0,0,1,1,0,1,1,0,2,2,3,3,2,3,3,2,1,1,3,3,2,3,3,2,4,3,3,2,4,3,3,2,2,2,1,2,2,1,3,3,3,3,3,3,2,2,2,2,2,2,2,2,1,1,4,3,3,3,4,3,3,3,3,3,2,3,3,2,3,2,2,2,3,2,2,2,2,2,1,2,2,1,1,1,2,2,1,2,2,1,0,0,2,2,1,2,2,1,3,2,2,1,3,2,2,1,1,1,0,1,1,0,1,1,2,2,1,2,2,1,2,2,2,2,2,2,1,1,4,4,2,4,4,2,3,2,2,3,2,2,2,2,1,2,2,1,0,0,1,1,0,1,1,0,2,2,3,3,2,3,3,2,1,1,3,3,2,3,3,2,4,3,3,2,4,3,3,2,2,2,1,2,2,1,3,3,3,3,3,3,2,2,2,2,2,2,2,2,1,1,4,3,3,3,4,3,3,3,3,3,2,3,3,2,3,2,2,2,3,2,2,2,2,2,1,2,2,1,1,1,2,2,1,2,2,1,0,0,2,2,1,2,2,1,3,2,2,1,3,2,2,1,1,1,0,1,1,0]

private theorem c176 : Direct.passZip n w 56 Depot.table ((Adaptive.Support501.routes.drop 176).take 16) ((shifts.drop 176).take 16) = true := by decide +kernel
private theorem c192 : Direct.passZip n w 56 Depot.table ((Adaptive.Support501.routes.drop 192).take 16) ((shifts.drop 192).take 16) = true := by decide +kernel
private theorem c208 : Direct.passZip n w 56 Depot.table ((Adaptive.Support501.routes.drop 208).take 16) ((shifts.drop 208).take 16) = true := by decide +kernel
private theorem c224 : Direct.passZip n w 56 Depot.table ((Adaptive.Support501.routes.drop 224).take 16) ((shifts.drop 224).take 16) = true := by decide +kernel
private theorem c240 : Direct.passZip n w 56 Depot.table ((Adaptive.Support501.routes.drop 240).take 16) ((shifts.drop 240).take 16) = true := by decide +kernel
private theorem c256 : Direct.passZip n w 56 Depot.table ((Adaptive.Support501.routes.drop 256).take 16) ((shifts.drop 256).take 16) = true := by decide +kernel
private theorem c272 : Direct.passZip n w 56 Depot.table ((Adaptive.Support501.routes.drop 272).take 16) ((shifts.drop 272).take 16) = true := by decide +kernel
private theorem c288 : Direct.passZip n w 56 Depot.table ((Adaptive.Support501.routes.drop 288).take 16) ((shifts.drop 288).take 16) = true := by decide +kernel
private theorem c304 : Direct.passZip n w 56 Depot.table ((Adaptive.Support501.routes.drop 304).take 16) ((shifts.drop 304).take 16) = true := by decide +kernel
private theorem c320 : Direct.passZip n w 56 Depot.table ((Adaptive.Support501.routes.drop 320).take 16) ((shifts.drop 320).take 16) = true := by decide +kernel
private theorem c336 : Direct.passZip n w 56 Depot.table ((Adaptive.Support501.routes.drop 336).take 16) ((shifts.drop 336).take 16) = true := by decide +kernel
private theorem c352 : Direct.passZip n w 56 Depot.table (Adaptive.Support501.routes.drop 352) (shifts.drop 352) = true := by decide +kernel

theorem passTail : Direct.passZip n w 56 Depot.table (Adaptive.Support501.routes.drop 176) (shifts.drop 176) = true :=
  (Direct.passZip_drop_split Adaptive.Support501.routes shifts 176 16 c176 (Direct.passZip_drop_split Adaptive.Support501.routes shifts 192 16 c192 (Direct.passZip_drop_split Adaptive.Support501.routes shifts 208 16 c208 (Direct.passZip_drop_split Adaptive.Support501.routes shifts 224 16 c224 (Direct.passZip_drop_split Adaptive.Support501.routes shifts 240 16 c240 (Direct.passZip_drop_split Adaptive.Support501.routes shifts 256 16 c256 (Direct.passZip_drop_split Adaptive.Support501.routes shifts 272 16 c272 (Direct.passZip_drop_split Adaptive.Support501.routes shifts 288 16 c288 (Direct.passZip_drop_split Adaptive.Support501.routes shifts 304 16 c304 (Direct.passZip_drop_split Adaptive.Support501.routes shifts 320 16 c320 (Direct.passZip_drop_split Adaptive.Support501.routes shifts 336 16 c336 c352)))))))))))

#print axioms passTail
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree501PartB

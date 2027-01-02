import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticScaleAdaptiveCompact503
import Uniform2754RimArithmeticFusionDepotLate34Closed2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503PartB
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def shifts : List Nat := [0,0,1,1,0,1,1,0,1,1,2,2,1,2,2,1,0,0,2,2,1,2,2,1,3,2,2,1,3,2,2,1,1,1,0,1,1,0,0,0,1,1,0,1,1,0,0,0,0,0,1,1,0,1,1,0,1,1,0,1,1,0,2,2,2,2,2,2,2,2,0,0,3,3,2,3,3,2,3,2,2,2,3,2,2,2,1,1,0,1,1,0,2,2,1,2,2,1,0,0,0,0,3,2,2,1,3,2,2,1,1,1,0,1,1,0,1,1,0,1,1,0,2,2,3,3,2,3,3,2,2,2,2,2,2,2,2,2,4,4,2,4,4,2,3,2,2,3,2,2,3,3,2,3,3,2,0,0,1,1,0,1,1,0,3,3,4,4,3,4,4,3,2,2,4,4,3,4,4,3,5,4,4,3,5,4,4,3,3,3,2,3,3,2,3,3,3,3,3,3,2,2,2,2,3,2,2,3,2,2,4,3,3,3,4,3,3,3,4,4,2,4,4,2,3,2,2,3,3,2,2,3,3,3,2,3,3,2,1,1,2,2,1,2,2,1,0,0,2,2,1,2,2,1,3,2,2,1,3,2,2,1,1,1,0,1,1,0,1,1,2,2,1,2,2,1,1,1,2,2,1,2,2,1,3,2,2,1,3,2,2,1,2,2,1,2,2,1,0,0,1,1,0,1,1,0,0,0,0,0,1,1,0,1,1,0,1,1,0,1,1,0,3,3,2,3,3,2,1,1,2,2,1,2,2,1,1,1,4,3,3,2,4,3,3,2,2,2,1,2,2,1,3,2,2,1,3,2,2,1,2,2,1,2,2,1,2,2,2,2,2,2,2,2,0,0,3,3,2,3,3,2,3,2,2,2,3,2,2,2,1,1,0,1,1,0,2,2,1,2,2,1,0,0,0,0,3,2,2,1,3,2,2,1,1,1,0,1,1,0,1,1,0,1,1,0]

private theorem c208 : Direct.passZip n w 56 Depot.table ((Adaptive.Support503.routes.drop 208).take 16) ((shifts.drop 208).take 16) = true := by decide +kernel
private theorem c224 : Direct.passZip n w 56 Depot.table ((Adaptive.Support503.routes.drop 224).take 16) ((shifts.drop 224).take 16) = true := by decide +kernel
private theorem c240 : Direct.passZip n w 56 Depot.table ((Adaptive.Support503.routes.drop 240).take 16) ((shifts.drop 240).take 16) = true := by decide +kernel
private theorem c256 : Direct.passZip n w 56 Depot.table ((Adaptive.Support503.routes.drop 256).take 16) ((shifts.drop 256).take 16) = true := by decide +kernel
private theorem c272 : Direct.passZip n w 56 Depot.table ((Adaptive.Support503.routes.drop 272).take 16) ((shifts.drop 272).take 16) = true := by decide +kernel
private theorem c288 : Direct.passZip n w 56 Depot.table ((Adaptive.Support503.routes.drop 288).take 16) ((shifts.drop 288).take 16) = true := by decide +kernel
private theorem c304 : Direct.passZip n w 56 Depot.table ((Adaptive.Support503.routes.drop 304).take 16) ((shifts.drop 304).take 16) = true := by decide +kernel
private theorem c320 : Direct.passZip n w 56 Depot.table ((Adaptive.Support503.routes.drop 320).take 16) ((shifts.drop 320).take 16) = true := by decide +kernel
private theorem c336 : Direct.passZip n w 56 Depot.table ((Adaptive.Support503.routes.drop 336).take 16) ((shifts.drop 336).take 16) = true := by decide +kernel
private theorem c352 : Direct.passZip n w 56 Depot.table ((Adaptive.Support503.routes.drop 352).take 16) ((shifts.drop 352).take 16) = true := by decide +kernel
private theorem c368 : Direct.passZip n w 56 Depot.table ((Adaptive.Support503.routes.drop 368).take 16) ((shifts.drop 368).take 16) = true := by decide +kernel
private theorem c384 : Direct.passZip n w 56 Depot.table ((Adaptive.Support503.routes.drop 384).take 16) ((shifts.drop 384).take 16) = true := by decide +kernel
private theorem c400 : Direct.passZip n w 56 Depot.table ((Adaptive.Support503.routes.drop 400).take 16) ((shifts.drop 400).take 16) = true := by decide +kernel
private theorem c416 : Direct.passZip n w 56 Depot.table (Adaptive.Support503.routes.drop 416) (shifts.drop 416) = true := by decide +kernel

theorem passTail : Direct.passZip n w 56 Depot.table (Adaptive.Support503.routes.drop 208) (shifts.drop 208) = true :=
  (Direct.passZip_drop_split Adaptive.Support503.routes shifts 208 16 c208 (Direct.passZip_drop_split Adaptive.Support503.routes shifts 224 16 c224 (Direct.passZip_drop_split Adaptive.Support503.routes shifts 240 16 c240 (Direct.passZip_drop_split Adaptive.Support503.routes shifts 256 16 c256 (Direct.passZip_drop_split Adaptive.Support503.routes shifts 272 16 c272 (Direct.passZip_drop_split Adaptive.Support503.routes shifts 288 16 c288 (Direct.passZip_drop_split Adaptive.Support503.routes shifts 304 16 c304 (Direct.passZip_drop_split Adaptive.Support503.routes shifts 320 16 c320 (Direct.passZip_drop_split Adaptive.Support503.routes shifts 336 16 c336 (Direct.passZip_drop_split Adaptive.Support503.routes shifts 352 16 c352 (Direct.passZip_drop_split Adaptive.Support503.routes shifts 368 16 c368 (Direct.passZip_drop_split Adaptive.Support503.routes shifts 384 16 c384 (Direct.passZip_drop_split Adaptive.Support503.routes shifts 400 16 c400 c416)))))))))))))

#print axioms passTail
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503PartB

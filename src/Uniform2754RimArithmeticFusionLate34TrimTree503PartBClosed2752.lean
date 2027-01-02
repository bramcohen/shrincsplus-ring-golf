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

private abbrev S (lo k : Nat)
    (h1 : Direct.passZip n w 56 Depot.table ((Adaptive.Support503.routes.drop lo).take k) ((shifts.drop lo).take k) = true)
    (h2 : Direct.passZip n w 56 Depot.table (Adaptive.Support503.routes.drop (lo + k)) (shifts.drop (lo + k)) = true) :=
  Direct.passZip_drop_split Adaptive.Support503.routes shifts lo k h1 h2

theorem passTail : Direct.passZip n w 56 Depot.table (Adaptive.Support503.routes.drop 208) (shifts.drop 208) = true :=
  S 208 16 (by decide +kernel) (S 224 16 (by decide +kernel) (S 240 16 (by decide +kernel) (S 256 16 (by decide +kernel) (S 272 16 (by decide +kernel) (S 288 16 (by decide +kernel) (S 304 16 (by decide +kernel) (S 320 16 (by decide +kernel) (S 336 16 (by decide +kernel) (S 352 16 (by decide +kernel) (S 368 16 (by decide +kernel) (S 384 16 (by decide +kernel) (S 400 16 (by decide +kernel) (by decide +kernel)))))))))))))

#print axioms passTail
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503PartB

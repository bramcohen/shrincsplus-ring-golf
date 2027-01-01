import Uniform2754RimArithmeticEndIntervalGrid34Closed2752
import Uniform2754RimArithmeticFusionChain
import Uniform2754RimArithmeticFusionEarly34DataClosed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34.Depot
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
def domain : Rows := [((0, 0),[]),
((0, 1),[]),
((0, 2),[]),
((0, 3),[]),
((1, 1),[]),
((1, 2),[]),
((1, 3),[]),
((2, 3),[])]
def table : Moments := Cap.lookup 3 n grid
def demand : Need := (fun c _ => c < 6)
def store : Shelf := shelf n w table
theorem available : ∀ z ∈ domain, ∀ j ≤ n, shelf n w table z.1 j = store z.1 j := fun _ _ _ _ => rfl
#print axioms available
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34.Depot

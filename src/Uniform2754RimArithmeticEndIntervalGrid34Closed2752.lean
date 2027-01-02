import Uniform2754RimArithmeticEndIntervalBridge
import Uniform2754RimArithmeticFusionEarly34DataClosed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34
set_option maxRecDepth 30000
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 4096
theorem grid_shelf : ∀ z ∈ rows, ∀ j ≤ n,
    shelf n w (Cap.lookup 3 n grid) z.1 j = pages z.1 j := by
  have ok : (rows.all fun z => (List.range (n+1)).all fun j =>
      decide (shelf n w (Cap.lookup 3 n grid) z.1 j = pages z.1 j)) = true := by
    decide +kernel
  intro z hz j hj
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok z hz) j
    (List.mem_range.mpr (by omega)))

#print axioms grid_shelf
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34

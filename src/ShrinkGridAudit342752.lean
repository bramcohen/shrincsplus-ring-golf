import Uniform2754RimArithmeticFusionEarly34DataClosed2752
import Uniform2754RimArithmeticEndIntervalGrid34
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
abbrev Fresh34.grid := ClosedEarly34.grid
namespace GridAudit34
theorem sameGrid : Fresh34.grid = Early34.grid := rfl
theorem sameLookup : Cap.lookup 3 34 Fresh34.grid = Cap.lookup 3 34 Early34.grid :=
  congrArg (Cap.lookup 3 34) sameGrid
#print axioms sameGrid
#print axioms sameLookup
end GridAudit34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion

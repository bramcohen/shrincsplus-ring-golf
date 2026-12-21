import Uniform2754OrderedIntervalRows
import Uniform2754ChainRepairRoundLink
/-!
UNTESTED (not built by the author), and a PROBE: the cost of ONE ROW of an archive `Interval` check.

Each theorem checks one row `k` of the fast evaluator of mask `m = 4` against itself (`rowOK F F k (78 - k)`), by
`decide +kernel`.  Row `k = 0` has the most columns (78) and the largest sums; row `k = 77` has one.  A real check reads `X`
from a stored table, so its cost is between half of this and this.  Please build ONE theorem at a time (each in its own
build if the memory is tight) and report CPU and peak per theorem: `row4_77` first, then `row4_60`, `row4_40`, `row4_20`,
`row4_0`.

Remove this module once the rows are priced.

No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem row4_77 : rowOK (catalogue.fast 4) (catalogue.fast 4) 77 (78 - 77) = true := by decide +kernel

theorem row4_60 : rowOK (catalogue.fast 4) (catalogue.fast 4) 60 (78 - 60) = true := by decide +kernel

theorem row4_40 : rowOK (catalogue.fast 4) (catalogue.fast 4) 40 (78 - 40) = true := by decide +kernel

theorem row4_20 : rowOK (catalogue.fast 4) (catalogue.fast 4) 20 (78 - 20) = true := by decide +kernel

theorem row4_0 : rowOK (catalogue.fast 4) (catalogue.fast 4) 0 (78 - 0) = true := by decide +kernel

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded

import Uniform2754ChainRepairRoundSheets
import Uniform2754ChainRepairRoundLink
/-!
UNTESTED (not built by the author), and a PROBE for the kernel cost of ONE `Interval` check of the archive.

Primary asked to price one `Interval` check (the largest sheet) as a standalone `decide +kernel` before the six are written.
The stored sheets do not exist yet, so the probe checks the fast evaluator against ITSELF:

    verify (catalogue.fast m) (catalogue.fast m) 0 len = true

which makes the kernel evaluate `catalogue.fast m k h` at every `k + h < len` twice (once as `F`, once as the "stored" `X`).
A real check reads `X` from a stored table (cheap), so the cost of a real check is between half of this and this.
Mask `m = 4` is probed first (the profile of `front` with the largest sums; `m = 0` is the cheapest), at three sizes to see
the growth: `len = 20`, `40`, `78`.  `checked` turns each into `Interval F F 0 len`.

Build one theorem at a time (`probe4_20` first).  Remove this module once the real checks are priced.

No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem probe4_20 : verify (catalogue.fast 4) (catalogue.fast 4) 0 20 = true := by decide +kernel

theorem probe4_40 : verify (catalogue.fast 4) (catalogue.fast 4) 0 40 = true := by decide +kernel

theorem probe4_78 : verify (catalogue.fast 4) (catalogue.fast 4) 0 78 = true := by decide +kernel

theorem probe0_78 : verify (catalogue.fast 0) (catalogue.fast 0) 0 78 = true := by decide +kernel

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded

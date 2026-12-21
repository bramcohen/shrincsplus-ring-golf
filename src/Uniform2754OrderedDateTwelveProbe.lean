import Uniform2754OrderedDateTwelveLedger
/-!
UNTESTED (not built by the author), and a PROBE: it exists to find where the date-twelve evaluation is expensive.

Primary's build of the four row checks was killed at the memory cap.  Each probe evaluates ONE value of the sheet
`canonical36` (no factorials, no powers of 2048), so a failure here means that the evaluation of the sheet itself is
the cost, not the numerals of the row bound.  Each value is a probability scaled by `U = 2^128`, so it is at most `U`.

Build the probes one at a time (each is its own theorem): small `k + h` first (`k + h < 18` reads the stored grid data),
then larger sums.  Remove this module once the cost is understood.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Integers

set_option maxRecDepth 200000

theorem probe_0_0 : canonical36 0 0 ≤ Integers.U := by decide +kernel

theorem probe_5_5 : canonical36 5 5 ≤ Integers.U := by decide +kernel

theorem probe_20_10 : canonical36 20 10 ≤ Integers.U := by decide +kernel

theorem probe_77_0 : canonical36 77 0 ≤ Integers.U := by decide +kernel

end Uniform2754.OrderedAssign

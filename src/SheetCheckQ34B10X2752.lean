import SheetBounds2752
import SheetRatesQ342752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B10
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000

theorem checkedSheet : StageBound 16 10 34 8 (fastFinish 34) sheetRates := by
  refine fullSheet 16 10 34 8 (fastFinish 34) Compact.PackedCandidate.sQ34B10 (by decide) ?_ ?_ ?_
  · intro k hk
    interval_cases k <;> decide +kernel
  · intro k hk f hf
    interval_cases k <;> interval_cases f <;> decide +kernel
  intro f hf
  interval_cases f <;> decide +kernel
#print axioms checkedSheet
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B10

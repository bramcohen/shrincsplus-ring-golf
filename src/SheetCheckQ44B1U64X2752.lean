import SheetBounds2752
import SheetRatesQ442752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U64
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000

theorem checkedSheet : StageBound 64 1 44 10 Q44B2.sheetRates sheetRates := by
  refine fullSheet 64 1 44 10 Q44B2.sheetRates Compact.PackedCandidate.sQ44B1U64 (by decide) ?_ ?_ ?_
  · intro k hk
    interval_cases k <;> decide +kernel
  · intro k hk f hf
    interval_cases k <;> interval_cases f <;> decide +kernel
  intro f hf
  interval_cases f <;> decide +kernel
#print axioms checkedSheet
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U64

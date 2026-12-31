import SheetBounds2752
import SheetRatesQ442752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000

theorem checkedSheet : StageBound 16 10 44 10 (fastFinish 44) sheetRates := by
  refine fullSheet 16 10 44 10 (fastFinish 44) Compact.PackedCandidate.sQ44B10 (by decide) ?_ ?_ ?_
  · intro k hk
    interval_cases k
    · apply joinPieces <;> decide +kernel
    · apply joinPieces <;> decide +kernel
    · apply joinPieces <;> decide +kernel
    · apply joinPieces <;> decide +kernel
    · apply joinPieces <;> decide +kernel
    · apply joinPieces <;> decide +kernel
  · intro k hk f hf
    interval_cases k <;> interval_cases f <;> decide +kernel
  intro f hf
  interval_cases f <;> decide +kernel
#print axioms checkedSheet
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10

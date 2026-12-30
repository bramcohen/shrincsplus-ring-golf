import Uniform2754PairedHighQ30B9DataClosed2752
import Uniform2754PairedHighQ30B9Data
import ShrinkHighRange2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B9
set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false

theorem sheet_eq : Compact.ClosedGenerated.sQ30B9 = ((List.range 54).map Q30B9.localWords,
    (List.range 6).map Q30B9.tailWords, Q30B9.wideWord) := by
  apply beq_iff_eq.mp
  decide +kernel

theorem local_eq : localWords = Q30B9.localWords := by
  unfold localWords
  rw [sheet_eq]
  exact HighRange.read_range 54 _ (fun i => by rfl)

theorem tail_eq : tailWords = Q30B9.tailWords := by
  unfold tailWords
  rw [sheet_eq]
  exact HighRange.read_range 6 _ (fun i => by rfl)

theorem wide_eq : wideWord = Q30B9.wideWord := by
  unfold wideWord
  rw [sheet_eq]

theorem output_eq : output = Q30B9.output := by
  unfold output Q30B9.output
  rw [local_eq, wide_eq] <;> rfl

theorem tails_eq : tails = Q30B9.tails := by
  unfold tails Q30B9.tails
  rw [tail_eq] <;> rfl
#print axioms sheet_eq
#print axioms local_eq
#print axioms tail_eq
#print axioms wide_eq
#print axioms output_eq
#print axioms tails_eq
end Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B9

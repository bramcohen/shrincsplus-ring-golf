import Uniform2754PairedHighStage
import Uniform2754PairedHighQ30B10WidePacked2752
import Uniform2754PairedHighQ30B10K0Packed2752
import Uniform2754PairedHighQ30B10K1Packed2752
import Uniform2754PairedHighQ30B10K2Packed2752
import Uniform2754PairedHighQ30B10K3Packed2752
import Uniform2754PairedHighQ30B10K4Packed2752
import Uniform2754PairedHighQ30B10K5Packed2752
import Uniform2754PairedHighMassSound
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B10
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : StageBound 16 10 30 8 (fastFinish 30) output := by
  apply stageBound (A:=tails) (by decide) wideWord
  · intro f k
    simp only [output, read, read208, if_true,Nat.mul_comm k 3]
  · intro k hk
    interval_cases k
    · exact local0
    · exact local1
    · exact local2
    · exact local3
    · exact local4
    · exact local5
  · intro k hk f hf
    interval_cases k <;> interval_cases f
    · rw [← Mass.fastEq]; exact tail0f0
    · rw [← Mass.fastEq]; exact tail0f1
    · rw [← Mass.fastEq]; exact tail0f2
    · rw [← Mass.fastEq]; exact tail1f0
    · rw [← Mass.fastEq]; exact tail1f1
    · rw [← Mass.fastEq]; exact tail1f2
    · rw [← Mass.fastEq]; exact tail2f0
    · rw [← Mass.fastEq]; exact tail2f1
    · rw [← Mass.fastEq]; exact tail2f2
    · rw [← Mass.fastEq]; exact tail3f0
    · rw [← Mass.fastEq]; exact tail3f1
    · rw [← Mass.fastEq]; exact tail3f2
    · rw [← Mass.fastEq]; exact tail4f0
    · rw [← Mass.fastEq]; exact tail4f1
    · rw [← Mass.fastEq]; exact tail4f2
    · rw [← Mass.fastEq]; exact tail5f0
    · rw [← Mass.fastEq]; exact tail5f1
    · rw [← Mass.fastEq]; exact tail5f2
  · intro f hf
    interval_cases f
    · exact broad0
    · exact broad1
    · exact broad2
#print axioms complete
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B10

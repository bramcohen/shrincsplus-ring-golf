import Uniform2754PairedHighStage
import Uniform2754PairedHighQ44B1U64WidePacked2752
import Uniform2754PairedHighQ44B1U64K0Packed2752
import Uniform2754PairedHighQ44B1U64K1Packed2752
import Uniform2754PairedHighQ44B1U64K2Packed2752
import Uniform2754PairedHighQ44B1U64K3Packed2752
import Uniform2754PairedHighQ44B1U64K4Packed2752
import Uniform2754PairedHighQ44B1U64K5Packed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U64
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : StageBound 64 1 44 10 Q44B2.output output := by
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
    · exact tail0f0
    · exact tail0f1
    · exact tail0f2
    · exact tail1f0
    · exact tail1f1
    · exact tail1f2
    · exact tail2f0
    · exact tail2f1
    · exact tail2f2
    · exact tail3f0
    · exact tail3f1
    · exact tail3f2
    · exact tail4f0
    · exact tail4f1
    · exact tail4f2
    · exact tail5f0
    · exact tail5f1
    · exact tail5f2
  · intro f hf
    interval_cases f
    · exact broad0
    · exact broad1
    · exact broad2
#print axioms complete
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U64

import Uniform2754PairedHighDuoSoundPacked2752
import Uniform2754PairedHighQ44B2WidePacked2752
import Uniform2754PairedHighQ44B2K0Packed2752
import Uniform2754PairedHighQ44B2K1Packed2752
import Uniform2754PairedHighQ44B2K2Packed2752
import Uniform2754PairedHighQ44B2K3Packed2752
import Uniform2754PairedHighQ44B2K4Packed2752
import Uniform2754PairedHighQ44B2K5Packed2752
import Uniform2754PairedHighQ44B1U16WidePacked2752
import Uniform2754PairedHighQ44B1U16K0Packed2752
import Uniform2754PairedHighQ44B1U16K1Packed2752
import Uniform2754PairedHighQ44B1U16K2Packed2752
import Uniform2754PairedHighQ44B1U16K3Packed2752
import Uniform2754PairedHighQ44B1U16K4Packed2752
import Uniform2754PairedHighQ44B1U16K5Packed2752
import Uniform2754PairedHighQ44B1U32WidePacked2752
import Uniform2754PairedHighQ44B1U32K0Packed2752
import Uniform2754PairedHighQ44B1U32K1Packed2752
import Uniform2754PairedHighQ44B1U32K2Packed2752
import Uniform2754PairedHighQ44B1U32K3Packed2752
import Uniform2754PairedHighQ44B1U32K4Packed2752
import Uniform2754PairedHighQ44B1U32K5Packed2752
import Uniform2754PairedHighQ30B9WidePacked2752
import Uniform2754PairedHighQ30B9K0Packed2752
import Uniform2754PairedHighQ30B9K1Packed2752
import Uniform2754PairedHighQ30B9K2Packed2752
import Uniform2754PairedHighQ30B9K3Packed2752
import Uniform2754PairedHighQ30B9K4Packed2752
import Uniform2754PairedHighQ30B9K5Packed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B2
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 2 44 10 Q44B3.output output := by
  apply twoBound (A:=tails) (by decide) wideWord
  · intro f k
    simp only [output, read, read208, if_true,Nat.mul_comm k 3]
  · intro k hk
    interval_cases k
    · exact pair0
    · exact pair1
    · exact pair2
    · exact pair3
    · exact pair4
    · exact pair5
  · intro k hk f hl hf
    interval_cases k <;> interval_cases f
    · exact t0f1
    · exact t0f2
    · exact t1f1
    · exact t1f2
    · exact t2f1
    · exact t2f2
    · exact t3f1
    · exact t3f2
    · exact t4f1
    · exact t4f2
    · exact t5f1
    · exact t5f2
  · intro f hl hf
    interval_cases f
    · exact w1
    · exact w2
#print axioms complete
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B2
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U16
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 1 44 10 Q44B2.output output := by
  apply twoBound (A:=tails) (by decide) wideWord
  · intro f k
    simp only [output, read, read208, if_true,Nat.mul_comm k 3]
  · intro k hk
    interval_cases k
    · exact pair0
    · exact pair1
    · exact pair2
    · exact pair3
    · exact pair4
    · exact pair5
  · intro k hk f hl hf
    interval_cases k <;> interval_cases f
    · exact t0f1
    · exact t0f2
    · exact t1f1
    · exact t1f2
    · exact t2f1
    · exact t2f2
    · exact t3f1
    · exact t3f2
    · exact t4f1
    · exact t4f2
    · exact t5f1
    · exact t5f2
  · intro f hl hf
    interval_cases f
    · exact w1
    · exact w2
#print axioms complete
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U16
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U32
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 32 1 44 10 Q44B2.output output := by
  apply twoBound (A:=tails) (by decide) wideWord
  · intro f k
    simp only [output, read, read208, if_true,Nat.mul_comm k 3]
  · intro k hk
    interval_cases k
    · exact pair0
    · exact pair1
    · exact pair2
    · exact pair3
    · exact pair4
    · exact pair5
  · intro k hk f hl hf
    interval_cases k <;> interval_cases f
    · exact t0f1
    · exact t0f2
    · exact t1f1
    · exact t1f2
    · exact t2f1
    · exact t2f2
    · exact t3f1
    · exact t3f2
    · exact t4f1
    · exact t4f2
    · exact t5f1
    · exact t5f2
  · intro f hl hf
    interval_cases f
    · exact w1
    · exact w2
#print axioms complete
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U32
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B9
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 9 30 8 Q30B10.output output := by
  apply twoBound (A:=tails) (by decide) wideWord
  · intro f k
    simp only [output, read, read208, if_true,Nat.mul_comm k 3]
  · intro k hk
    interval_cases k
    · exact pair0
    · exact pair1
    · exact pair2
    · exact pair3
    · exact pair4
    · exact pair5
  · intro k hk f hl hf
    interval_cases k <;> interval_cases f
    · exact t0f1
    · exact t0f2
    · exact t1f1
    · exact t1f2
    · exact t2f1
    · exact t2f2
    · exact t3f1
    · exact t3f2
    · exact t4f1
    · exact t4f2
    · exact t5f1
    · exact t5f2
  · intro f hl hf
    interval_cases f
    · exact w1
    · exact w2
#print axioms complete
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B9

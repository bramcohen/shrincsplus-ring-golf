import Uniform2754PairedHighDuoSoundPacked2752
import Uniform2754PairedHighQ34B1U16WidePacked2752
import Uniform2754PairedHighQ34B1U16K0Packed2752
import Uniform2754PairedHighQ34B1U16K1Packed2752
import Uniform2754PairedHighQ34B1U16K2Packed2752
import Uniform2754PairedHighQ34B1U16K3Packed2752
import Uniform2754PairedHighQ34B1U16K4Packed2752
import Uniform2754PairedHighQ34B1U16K5Packed2752
import Uniform2754PairedHighQ34B1U32WidePacked2752
import Uniform2754PairedHighQ34B1U32K0Packed2752
import Uniform2754PairedHighQ34B1U32K1Packed2752
import Uniform2754PairedHighQ34B1U32K2Packed2752
import Uniform2754PairedHighQ34B1U32K3Packed2752
import Uniform2754PairedHighQ34B1U32K4Packed2752
import Uniform2754PairedHighQ34B1U32K5Packed2752
import Uniform2754PairedHighQ44B8WidePacked2752
import Uniform2754PairedHighQ44B8K0Packed2752
import Uniform2754PairedHighQ44B8K1Packed2752
import Uniform2754PairedHighQ44B8K2Packed2752
import Uniform2754PairedHighQ44B8K3Packed2752
import Uniform2754PairedHighQ44B8K4Packed2752
import Uniform2754PairedHighQ44B8K5Packed2752
import Uniform2754PairedHighQ44B7WidePacked2752
import Uniform2754PairedHighQ44B7K0Packed2752
import Uniform2754PairedHighQ44B7K1Packed2752
import Uniform2754PairedHighQ44B7K2Packed2752
import Uniform2754PairedHighQ44B7K3Packed2752
import Uniform2754PairedHighQ44B7K4Packed2752
import Uniform2754PairedHighQ44B7K5Packed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U16
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 1 34 8 Q34B2.output output := by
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
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U16
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U32
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 32 1 34 8 Q34B2.output output := by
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
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U32
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B8
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 8 44 10 Q44B9.output output := by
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
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B8
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B7
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 7 44 10 Q44B8.output output := by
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
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B7

import Uniform2754PairedHighDuoSoundPacked2752
import Uniform2754PairedHighQ34B9WidePacked2752
import Uniform2754PairedHighQ34B9K0Packed2752
import Uniform2754PairedHighQ34B9K1Packed2752
import Uniform2754PairedHighQ34B9K2Packed2752
import Uniform2754PairedHighQ34B9K3Packed2752
import Uniform2754PairedHighQ34B9K4Packed2752
import Uniform2754PairedHighQ34B9K5Packed2752
import Uniform2754PairedHighQ34B8WidePacked2752
import Uniform2754PairedHighQ34B8K0Packed2752
import Uniform2754PairedHighQ34B8K1Packed2752
import Uniform2754PairedHighQ34B8K2Packed2752
import Uniform2754PairedHighQ34B8K3Packed2752
import Uniform2754PairedHighQ34B8K4Packed2752
import Uniform2754PairedHighQ34B8K5Packed2752
import Uniform2754PairedHighQ34B7WidePacked2752
import Uniform2754PairedHighQ34B7K0Packed2752
import Uniform2754PairedHighQ34B7K1Packed2752
import Uniform2754PairedHighQ34B7K2Packed2752
import Uniform2754PairedHighQ34B7K3Packed2752
import Uniform2754PairedHighQ34B7K4Packed2752
import Uniform2754PairedHighQ34B7K5Packed2752
import Uniform2754PairedHighQ34B6WidePacked2752
import Uniform2754PairedHighQ34B6K0Packed2752
import Uniform2754PairedHighQ34B6K1Packed2752
import Uniform2754PairedHighQ34B6K2Packed2752
import Uniform2754PairedHighQ34B6K3Packed2752
import Uniform2754PairedHighQ34B6K4Packed2752
import Uniform2754PairedHighQ34B6K5Packed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B9
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 9 34 8 Q34B10.output output := by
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
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B9
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B8
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 8 34 8 Q34B9.output output := by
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
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B8
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B7
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 7 34 8 Q34B8.output output := by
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
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B7
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B6
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 6 34 8 Q34B7.output output := by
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
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B6

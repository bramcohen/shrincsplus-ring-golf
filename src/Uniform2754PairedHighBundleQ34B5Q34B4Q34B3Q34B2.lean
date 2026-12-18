import Uniform2754PairedHighDuoSound
import Uniform2754PairedHighQ34B5Wide
import Uniform2754PairedHighQ34B5K0
import Uniform2754PairedHighQ34B5K1
import Uniform2754PairedHighQ34B5K2
import Uniform2754PairedHighQ34B5K3
import Uniform2754PairedHighQ34B5K4
import Uniform2754PairedHighQ34B5K5
import Uniform2754PairedHighQ34B4Wide
import Uniform2754PairedHighQ34B4K0
import Uniform2754PairedHighQ34B4K1
import Uniform2754PairedHighQ34B4K2
import Uniform2754PairedHighQ34B4K3
import Uniform2754PairedHighQ34B4K4
import Uniform2754PairedHighQ34B4K5
import Uniform2754PairedHighQ34B3Wide
import Uniform2754PairedHighQ34B3K0
import Uniform2754PairedHighQ34B3K1
import Uniform2754PairedHighQ34B3K2
import Uniform2754PairedHighQ34B3K3
import Uniform2754PairedHighQ34B3K4
import Uniform2754PairedHighQ34B3K5
import Uniform2754PairedHighQ34B2Wide
import Uniform2754PairedHighQ34B2K0
import Uniform2754PairedHighQ34B2K1
import Uniform2754PairedHighQ34B2K2
import Uniform2754PairedHighQ34B2K3
import Uniform2754PairedHighQ34B2K4
import Uniform2754PairedHighQ34B2K5
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B5
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 5 34 8 Q34B6.output output := by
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
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B5
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B4
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 4 34 8 Q34B5.output output := by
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
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B4
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B3
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 3 34 8 Q34B4.output output := by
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
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B3
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B2
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 2 34 8 Q34B3.output output := by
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
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B2

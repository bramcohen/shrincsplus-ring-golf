import Uniform2754PairedHighDuoSound
import Uniform2754PairedHighQ30B4Wide
import Uniform2754PairedHighQ30B4K0
import Uniform2754PairedHighQ30B4K1
import Uniform2754PairedHighQ30B4K2
import Uniform2754PairedHighQ30B4K3
import Uniform2754PairedHighQ30B4K4
import Uniform2754PairedHighQ30B4K5
import Uniform2754PairedHighQ30B3Wide
import Uniform2754PairedHighQ30B3K0
import Uniform2754PairedHighQ30B3K1
import Uniform2754PairedHighQ30B3K2
import Uniform2754PairedHighQ30B3K3
import Uniform2754PairedHighQ30B3K4
import Uniform2754PairedHighQ30B3K5
import Uniform2754PairedHighQ30B1U16Wide
import Uniform2754PairedHighQ30B1U16K0
import Uniform2754PairedHighQ30B1U16K1
import Uniform2754PairedHighQ30B1U16K2
import Uniform2754PairedHighQ30B1U16K3
import Uniform2754PairedHighQ30B1U16K4
import Uniform2754PairedHighQ30B1U16K5
import Uniform2754PairedHighQ30B1U32Wide
import Uniform2754PairedHighQ30B1U32K0
import Uniform2754PairedHighQ30B1U32K1
import Uniform2754PairedHighQ30B1U32K2
import Uniform2754PairedHighQ30B1U32K3
import Uniform2754PairedHighQ30B1U32K4
import Uniform2754PairedHighQ30B1U32K5
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B4
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 4 30 8 Q30B5.output output := by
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
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B4
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B3
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 3 30 8 Q30B4.output output := by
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
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B3
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B1U16
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 1 30 8 Q30B2.output output := by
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
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B1U16
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B1U32
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 32 1 30 8 Q30B2.output output := by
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
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B1U32

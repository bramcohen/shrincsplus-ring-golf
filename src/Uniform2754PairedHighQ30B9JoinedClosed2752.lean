import Uniform2754PairedHighDuoSound
import Uniform2754PairedHighQ30B9WideClosed2752
import Uniform2754PairedHighQ30B9K0Closed2752
import Uniform2754PairedHighQ30B9K1Closed2752
import Uniform2754PairedHighQ30B9K2Closed2752
import Uniform2754PairedHighQ30B9K3Closed2752
import Uniform2754PairedHighQ30B9K4Closed2752
import Uniform2754PairedHighQ30B9K5Closed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B9
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBound)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 9 30 8 ClosedQ30B10.output output := by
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
end Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B9

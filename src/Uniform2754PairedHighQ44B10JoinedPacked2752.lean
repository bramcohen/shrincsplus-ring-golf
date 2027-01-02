import Uniform2754PairedHighQ44B10WidePacked2752
import Uniform2754PairedHighQ44B10K0Packed2752
import Uniform2754PairedHighQ44B10K1Packed2752
import Uniform2754PairedHighQ44B10K2Packed2752
import Uniform2754PairedHighQ44B10K3Packed2752
import Uniform2754PairedHighQ44B10K4Packed2752
import Uniform2754PairedHighQ44B10K5Packed2752
import Uniform2754PairedHighMassSound
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : StageBound 16 10 44 10 (fastFinish 44) output :=
  stageBoundQKC (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) (Mass.toC k0) (Mass.toC k1) (Mass.toC k2) (Mass.toC k3) (Mass.toC k4) k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10

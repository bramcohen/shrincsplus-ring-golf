import Uniform2754PairedHighQ44B9WidePacked2752
import Uniform2754PairedHighQ44B9K0Packed2752
import Uniform2754PairedHighQ44B9K1Packed2752
import Uniform2754PairedHighQ44B9K2Packed2752
import Uniform2754PairedHighQ44B9K3Packed2752
import Uniform2754PairedHighQ44B9K4Packed2752
import Uniform2754PairedHighQ44B9K5Packed2752
import Uniform2754PairedHighMassSound
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : StageBound 16 9 44 10 Q44B10.output output :=
  stageBoundQKC (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) (Mass.toC k0) (Mass.toC k1) (Mass.toC k2) (Mass.toC k3) (Mass.toC k4) (Mass.toC k5) wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9

import Uniform2754PairedHighQ44B1U64WidePacked2752
import Uniform2754PairedHighQ44B1U64K0Packed2752
import Uniform2754PairedHighQ44B1U64K1Packed2752
import Uniform2754PairedHighQ44B1U64K2Packed2752
import Uniform2754PairedHighQ44B1U64K3Packed2752
import Uniform2754PairedHighQ44B1U64K4Packed2752
import Uniform2754PairedHighQ44B1U64K5Packed2752
import Uniform2754PairedHighMassSound
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U64
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : StageBound 64 1 44 10 Q44B2.output output :=
  stageBoundQKC (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U64

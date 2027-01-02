import Uniform2754PairedHighDuoSoundPacked2752
import Uniform2754PairedHighQ44B6WidePacked2752
import Uniform2754PairedHighQ44B6K0Packed2752
import Uniform2754PairedHighQ44B6K1Packed2752
import Uniform2754PairedHighQ44B6K2Packed2752
import Uniform2754PairedHighQ44B6K3Packed2752
import Uniform2754PairedHighQ44B6K4Packed2752
import Uniform2754PairedHighQ44B6K5Packed2752
import Uniform2754PairedHighQ44B5WidePacked2752
import Uniform2754PairedHighQ44B5K0Packed2752
import Uniform2754PairedHighQ44B5K1Packed2752
import Uniform2754PairedHighQ44B5K2Packed2752
import Uniform2754PairedHighQ44B5K3Packed2752
import Uniform2754PairedHighQ44B5K4Packed2752
import Uniform2754PairedHighQ44B5K5Packed2752
import Uniform2754PairedHighQ44B4WidePacked2752
import Uniform2754PairedHighQ44B4K0Packed2752
import Uniform2754PairedHighQ44B4K1Packed2752
import Uniform2754PairedHighQ44B4K2Packed2752
import Uniform2754PairedHighQ44B4K3Packed2752
import Uniform2754PairedHighQ44B4K4Packed2752
import Uniform2754PairedHighQ44B4K5Packed2752
import Uniform2754PairedHighQ44B3WidePacked2752
import Uniform2754PairedHighQ44B3K0Packed2752
import Uniform2754PairedHighQ44B3K1Packed2752
import Uniform2754PairedHighQ44B3K2Packed2752
import Uniform2754PairedHighQ44B3K3Packed2752
import Uniform2754PairedHighQ44B3K4Packed2752
import Uniform2754PairedHighQ44B3K5Packed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B6
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 6 44 10 Q44B7.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B6
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B5
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 5 44 10 Q44B6.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B5
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B4
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 4 44 10 Q44B5.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B4
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B3
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 3 44 10 Q44B4.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B3

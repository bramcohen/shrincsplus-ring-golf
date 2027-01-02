import Uniform2754PairedHighDuoSoundPacked2752
import Uniform2754PairedHighQ34B5WidePacked2752
import Uniform2754PairedHighQ34B5K0Packed2752
import Uniform2754PairedHighQ34B5K1Packed2752
import Uniform2754PairedHighQ34B5K2Packed2752
import Uniform2754PairedHighQ34B5K3Packed2752
import Uniform2754PairedHighQ34B5K4Packed2752
import Uniform2754PairedHighQ34B5K5Packed2752
import Uniform2754PairedHighQ34B4WidePacked2752
import Uniform2754PairedHighQ34B4K0Packed2752
import Uniform2754PairedHighQ34B4K1Packed2752
import Uniform2754PairedHighQ34B4K2Packed2752
import Uniform2754PairedHighQ34B4K3Packed2752
import Uniform2754PairedHighQ34B4K4Packed2752
import Uniform2754PairedHighQ34B4K5Packed2752
import Uniform2754PairedHighQ34B3WidePacked2752
import Uniform2754PairedHighQ34B3K0Packed2752
import Uniform2754PairedHighQ34B3K1Packed2752
import Uniform2754PairedHighQ34B3K2Packed2752
import Uniform2754PairedHighQ34B3K3Packed2752
import Uniform2754PairedHighQ34B3K4Packed2752
import Uniform2754PairedHighQ34B3K5Packed2752
import Uniform2754PairedHighQ34B2WidePacked2752
import Uniform2754PairedHighQ34B2K0Packed2752
import Uniform2754PairedHighQ34B2K1Packed2752
import Uniform2754PairedHighQ34B2K2Packed2752
import Uniform2754PairedHighQ34B2K3Packed2752
import Uniform2754PairedHighQ34B2K4Packed2752
import Uniform2754PairedHighQ34B2K5Packed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B5
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 5 34 8 Q34B6.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B5
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B4
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 4 34 8 Q34B5.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B4
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B3
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 3 34 8 Q34B4.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B3
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B2
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 2 34 8 Q34B3.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B2

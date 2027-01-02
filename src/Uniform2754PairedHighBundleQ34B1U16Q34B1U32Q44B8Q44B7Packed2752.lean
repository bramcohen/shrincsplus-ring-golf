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
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 1 34 8 Q34B2.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U16
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U32
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 32 1 34 8 Q34B2.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U32
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B8
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 8 44 10 Q44B9.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B8
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B7
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 7 44 10 Q44B8.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B7

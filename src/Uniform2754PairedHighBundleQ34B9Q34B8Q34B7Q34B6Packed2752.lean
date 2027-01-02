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
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 9 34 8 Q34B10.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B9
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B8
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 8 34 8 Q34B9.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B8
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B7
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 7 34 8 Q34B8.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B7
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B6
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 6 34 8 Q34B7.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B6

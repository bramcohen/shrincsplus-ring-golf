import Uniform2754PairedHighDuoSoundPacked2752
import Uniform2754PairedHighQ30B8WidePacked2752
import Uniform2754PairedHighQ30B8K0Packed2752
import Uniform2754PairedHighQ30B8K1Packed2752
import Uniform2754PairedHighQ30B8K2Packed2752
import Uniform2754PairedHighQ30B8K3Packed2752
import Uniform2754PairedHighQ30B8K4Packed2752
import Uniform2754PairedHighQ30B8K5Packed2752
import Uniform2754PairedHighQ30B7WidePacked2752
import Uniform2754PairedHighQ30B7K0Packed2752
import Uniform2754PairedHighQ30B7K1Packed2752
import Uniform2754PairedHighQ30B7K2Packed2752
import Uniform2754PairedHighQ30B7K3Packed2752
import Uniform2754PairedHighQ30B7K4Packed2752
import Uniform2754PairedHighQ30B7K5Packed2752
import Uniform2754PairedHighQ30B6WidePacked2752
import Uniform2754PairedHighQ30B6K0Packed2752
import Uniform2754PairedHighQ30B6K1Packed2752
import Uniform2754PairedHighQ30B6K2Packed2752
import Uniform2754PairedHighQ30B6K3Packed2752
import Uniform2754PairedHighQ30B6K4Packed2752
import Uniform2754PairedHighQ30B6K5Packed2752
import Uniform2754PairedHighQ30B5WidePacked2752
import Uniform2754PairedHighQ30B5K0Packed2752
import Uniform2754PairedHighQ30B5K1Packed2752
import Uniform2754PairedHighQ30B5K2Packed2752
import Uniform2754PairedHighQ30B5K3Packed2752
import Uniform2754PairedHighQ30B5K4Packed2752
import Uniform2754PairedHighQ30B5K5Packed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B8
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 8 30 8 Q30B9.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B8
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B7
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 7 30 8 Q30B8.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B7
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B6
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 6 30 8 Q30B7.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B6
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B5
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank (twoBoundQK)
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
theorem complete : Duo.Two 16 5 30 8 Q30B6.output output :=
  twoBoundQK (fun _ k => by simp only [output, read, read208, if_true, Nat.mul_comm k 3]) k0 k1 k2 k3 k4 k5 wideOK
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B5

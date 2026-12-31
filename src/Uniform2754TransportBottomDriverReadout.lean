import Uniform2754TransportBottomDriverTrace
namespace Uniform2754.Compiler.Channel
open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Projection
 (Dig DigTab Starts frame opening askHash askSign askHash_ok askSign_ok chosen)
open _root_.Alias29.TableRun
open _root_.Alias29.Digest (Answer)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
set_option exponentiation.threshold 10000
variable (d : Dig) (r : Starts) (T : DigTab) (b : CoreState) (x : Salt) (m : Message)
def digestAt :=
 if (b.mst m).hon = some x then (b.mst m).dig else (b.cache (x,m)).getD none
def signedAt :=
 if ∃ y, IsSignedAt b m y then (b.mst m).hon.bind fun y => (b.mst m).dig.map fun z => (y,z)
 else none
end
end Uniform2754.Compiler.Channel

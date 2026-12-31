import Alias29ColumnCoins
import Alias29ColumnSignal
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 310000
set_option maxRecDepth 2900
set_option exponentiation.threshold 10000
abbrev Starts := Message → Salt
variable (d : Dig) (r : Starts) (T : DigTab)
def chosen (m : Message) :=
 (ewalk d m (r m) T d.T 0 (fun _ => none)).1
def opening (m : Message) :=
 (chosen d r T m).bind (fun x => (T (x,m)).map (fun y => (x,y)))
end
end Short2755.Primary.RootGame.Alias29.External.Projection

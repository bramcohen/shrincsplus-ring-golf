import Alias29ColumnEagerInv
import Alias29ColumnDraws
import Alias29ColumnTabs
import Alias29ColumnJoint
namespace Short2755.Primary.RootGame.Alias29.External.Stopped
open Windows RateAudit Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open _root_.Alias29.TableRun
open Projection
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
variable {Msg D : Type} [DecidableEq Msg] [Fintype Msg] [Inhabited D]
 (g : Game D) (d : ProbComp (Option D))
 (A : Adv Salt Msg D) (q L : Nat) (w : Row)
abbrev Disc (Msg D : Type) := Core Salt Msg D
def signal (c : Disc Msg D) :=
 ∃ p ∈ advSeen c, ¬ isHonestSig c p.1 p.2.1 p.2.2 ∧ g.covered c.sd p.2.2
end
end Short2755.Primary.RootGame.Alias29.External.Stopped

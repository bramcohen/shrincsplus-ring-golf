import Alias29ColumnTabs
namespace Alias29.TableRun
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open scoped ENNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
def IsSignedAt (c : Core G Msg D) (m : Msg) (x : G) : Prop :=
 ∃ g, c.mst m = .signedFresh x g ∨ ∃ k, c.mst m = .signedEarly x g k
end Alias29.TableRun

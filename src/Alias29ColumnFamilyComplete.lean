import Alias29ColumnFamilyValue
import Alias29ColumnFamilyProduce
namespace Alias29.Shortage.Keys.Family.Fts
open ShrincsGolf OracleComp OracleSpec Alias29.Images Alias29.Images.Ring Alias29.Images.FieldTree
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Machine.Base
open Short2755.Primary.RootGame.FitsCert
noncomputable section
set_option maxRecDepth 680
set_option maxHeartbeats 100000
set_option exponentiation.threshold 10000

open Alias29.Digest
attribute [local irreducible] Plan.rounds Alias29.Digest.layout
variable {D : Finset Query}
def tips (key : BitVec 128) (a : P) (x : D → Ans) : Leaves :=
  raw key (rep a) (Final.table x)
theorem exactTips (key : BitVec 128) (a : Accepted) (x : D → Ans) :
    tips key (Fields.coord a) x = raw key a (Final.table x) :=
  value (coord _) (fun _ _ _ => rfl)
def data (D : Finset Query) : Data D :=
  sources tips fun _ _ _ _ u => value rfl (tableAgrees u _)
def layers (cap : OpenSpace D) := make cap (data D)
#print axioms layers
#print axioms exactTips
end
end Alias29.Shortage.Keys.Family.Fts

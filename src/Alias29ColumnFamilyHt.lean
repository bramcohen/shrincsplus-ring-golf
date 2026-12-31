import Alias29SrStable
import Alias29ColumnFamilySource
namespace Alias29.Shortage.Keys.Family.Ht
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 750000
open OracleComp OracleSpec Tree.FixedLeaf
open ShrincsGolfCandidate.S2795.Scheme
def available (q : Query) := qLow q%4096 ∈ ([0,256,2304,1] : List Nat)
variable (L T : Nat)
variable {h g : Hash}
def Agree (h g : Hash) : Prop := ∀ q : Query, available q → h q = g q
variable (e : Agree h g)
include e
end
end Alias29.Shortage.Keys.Family.Ht

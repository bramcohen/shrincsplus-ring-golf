import Alias29SrShared
import Alias29Cycles
import Alias29ColumnPhysical
import Alias29PkExecution
namespace Alias29.Shortage
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 750000
theorem hiBitNat (x : FieldTree.Node) : nodeHiBit x = x.toNat / 2^128 := by
 have b := x.isLt
 rw [nodeHiBit,BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq]
 simp only [decide_eq_true_eq]
 split <;> omega
def qLow (q : Query) := (unpackWord q.2 0).toNat % 65536
def LeafCall (q : Query) := qLow q ≠ 0x3200 ∧ qLow q ≠ 0x3a00
attribute [local irreducible] siteBook
end
end Alias29.Shortage

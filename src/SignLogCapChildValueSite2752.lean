import SignLogCapChildValueHalf2752
import SignLogCapChildTreePorts2752

/-! See docs/reduction/SignLogCapChildTipSelectors2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.TipRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders (TreeModel lowBits stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue tipValue)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {Q V : Type} {e : Atom ↪ Q} {z : Q → Ans} {s : Shape} {m n : Nat}

variable {j : Nat}

theorem tipLeft (load : Inputs) (hj : j < 64) :
    lhs (lhs (tipAt load j hj).run) = (halfAt load (2*j) (by omega)).run := by
  exact FixedTree.shiftStart (show 2*(2*j) = 4*j by omega) (halfAt load (2*j) (by omega))

theorem tipRight (load : Inputs) (hj : j < 64) :
    rhs (lhs (tipAt load j hj).run) = (halfAt load (2*j+1) (by omega)).run := by
  exact FixedTree.shiftStart (show 2*(2*j+1) = 4*j+2 by omega) (halfAt load (2*j+1) (by omega))

theorem tipPacket (load : Inputs) (hj : j < 64) (x y : Endpoint) :
    rhs (tipAt load j hj).run (x,y) = Atom.tip ⟨j,hj⟩ x y := rfl

def resultAt (a : Atom → Ans) (load : Inputs) (j : Nat) (hj : j < 64) (i : Nat) :=
  labelDec (a (.tip ⟨j,hj⟩
    (halfOut a load (2*j) (by omega) (PairOrder.atPair i).1)
    (halfOut a load (2*j+1) (by omega) (PairOrder.atPair i).2)))

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.TipRead
end

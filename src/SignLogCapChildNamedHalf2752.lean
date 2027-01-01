import SignLogCapChildNamedLoad2752

/-! See docs/reduction/SignLogCapChildNamedPackets2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders (TreeModel lowBits stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue tipValue)
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Digest (Place)
open Uniform2754.Calls
open Alias29.U2752.SignerLog
open Signer.MenuChain (Triple)
set_option exponentiation.threshold 600
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {p : Place} {x y : Endpoint} {l r : Triple} {s : MachineState} {g : Hash}

open Signer.MenuMiss (degree)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (quarterValue halfValue)
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed (Selectors)
open TipRead (quarterOut halfOut)
open PairOrder (coord atPair)
variable {a : Atom → Ans} {h : Height} {bank : Uniform2752.GiveUp.LogRows.Orders.OwnerModel.Inputs}

theorem readHalf (ok : Agrees p g a) (hp : (s.getMem 4320).toNat = Keys.pos p)
    (sel : Selectors s) (got : AtLoad h s bank) {o b i : Nat}
    (ho : o < h.count) (hb : b < 2) (hi : i < 25) (j : Nat)
    (lt : j < 128) (hj : j = 2*o+b) :
    Represents (halfValue g s o b i).1 (halfOut a bank j lt i) := by
  have base : Signer.MenuMiss.parent o b = baseAt 0 ⟨j,by omega⟩ := by
    simp only [Signer.MenuMiss.parent,baseAt,hj,Fin.val_zero]
    omega
  have left := readQuarter ok hp sel got ho hb (by decide : 0 < 2) hi
    ⟨2*j,by omega⟩ (by change 2*j = 4*o+2*b+0; omega)
  have right := readQuarter ok hp sel got ho hb (by decide : 1 < 2) hi
    ⟨2*j+1,by omega⟩ (by change 2*j+1 = 4*o+2*b+1; omega)
  rw [halfValue,base]
  exact endValue ok hp 0 ⟨j,by omega⟩ (degree s 0) 0 left right

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
end

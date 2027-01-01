import SignLogCapChildNamedInitial2752
import SignLogCapChildNamedEnd2752
import SignLogCapChildPairSeek2752

/-! See docs/reduction/SignLogCapChildNamedPackets2752.md and SignLogCapChildQuarterLoad2752.md. -/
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

open Signer.MenuMiss (row nonce degree)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (quarterValue halfValue chain)
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed (Selectors)
open TipRead (quarterOut halfOut)
open PairOrder (coord atPair)
variable {a : Atom → Ans} {h : Height} {bank : Uniform2752.GiveUp.LogRows.Orders.OwnerModel.Inputs}

def readBank (s : MachineState) : Uniform2752.GiveUp.LogRows.Orders.OwnerModel.Inputs := fun j =>
  let ptr := Signer.MenuMiss.w (0x44000 + 64*j.val)
  fields (Signer.MenuChain.load s ptr) (Signer.MenuChain.load s (ptr+32))

def AtLoad (h : Height) (s : MachineState) (bank : Uniform2752.GiveUp.LogRows.Orders.OwnerModel.Inputs) :=
  ∀ j : Fin 256, j.val < 4*h.count → bank j = readBank s j

theorem ownLoad (h : Height) (s : MachineState) : AtLoad h s (readBank s) := fun _ _ => rfl

theorem readQuarter (ok : Agrees p g a) (hp : (s.getMem 4320).toNat = Keys.pos p)
    (sel : Selectors s) (got : AtLoad h s bank) {o b c i : Nat}
    (ho : o < h.count) (hb : b < 2) (hc : c < 2) (hi : i < 25)
    (j : Fin 256) (hj : j.val = 4*o+2*b+c) :
    Represents (quarterValue g s o b c i).1 (quarterOut a bank j (coord i c)) := by
  have sm : coord i c < 5 := by
    have := PairOrder.livePair (m := 5) (n := i) (by decide) hi
    unfold coord
    split <;> omega
  have base : Signer.MenuMiss.serial o b c = baseAt 1 j := by
    simp only [Signer.MenuMiss.serial,baseAt,hj,show (1 : Fin 2).val = 1 from rfl]
    omega
  have ptr : row o b c = Signer.MenuMiss.w (0x44000+64*j.val) := by rw [row,hj]
  rw [quarterValue,sel.nonce hi hc,base,ptr,quarterOut,TipRead.seedValue,
    show (⟨coord i c%5,by omega⟩ : Fin 5) = ⟨coord i c,sm⟩ from Fin.ext (Nat.mod_eq_of_lt sm),
    got j (by omega)]
  exact walkSeven ok hp 1 j (degree s 1)
    (initialCall ok hp j ⟨coord i c,sm⟩ _ _)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
end

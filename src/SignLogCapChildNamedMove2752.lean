import SignLogCapChildNamedLoad2752
import SignLogCapChildVisitInputs2752

/-! See docs/reduction/SignLogCapChildQuarterLoad2752.md. -/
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

open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed (LabelLanes)
open Signer.MenuChain (load)
variable {t : MachineState} {h : Height} {i : Nat}

theorem laneLoad (same : LabelLanes h s t) (hi : i < 8*h.count) :
    load t (Row2.dst .labels i) = load s (Row2.dst .labels i) := by
  have lo := same i hi 0 (by unfold Row2.Lane; simp)
  rw [show Row2.dst .labels i + 0 = Row2.dst .labels i from BitVec.add_zero _] at lo
  rw [load,load,lo,same i hi 8 (by unfold Row2.Lane; simp),
    same i hi 16 (by unfold Row2.Lane; simp)]

theorem across (same : LabelLanes h s t) : AtLoad h t (readBank s) := by
  intro j hj
  have l : Signer.MenuMiss.w (0x44000+64*j.val) = Row2.dst .labels (2*j.val) := by
    unfold Signer.MenuMiss.w Row2.dst Row2.word
    congr 1
    omega
  have r : Row2.dst .labels (2*j.val) + 32 = Row2.dst .labels (2*j.val+1) := by
    unfold Row2.dst Row2.word
    rw [show (32 : Word) = BitVec.ofNat 64 32 from rfl,bv_ofNat_add]
    congr 1
  simp only [readBank,l,r,laneLoad same (by omega : 2*j.val < 8*h.count),
    laneLoad same (by omega : 2*j.val+1 < 8*h.count)]

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
end

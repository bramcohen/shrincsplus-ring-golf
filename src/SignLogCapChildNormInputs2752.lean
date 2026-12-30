import SignLogCapChildNormPoint2752

/-! See docs/reduction/SignLogCapChildNormalized2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogCap.OwnerStart (Installation)
open Alias29.U2752.LogCap.OwnerPass (Prepared)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial room)
open Alias29.U2752.SignerLog.Scan.OfferWire (answer FieldsAt)
open Alias29.U2752.SignerLog.Scan.TargetStages
  (SearchStart Primed ownerStart readTarget RingFields)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.Digest (Place Mark)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open Attached.Route (height)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {boot s t : MachineState} {mark : Mark} {g : Hash}
  {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {n : Nat}

open Alias29.U2752.SignerLog.Scan.TargetStages (pay_args paid_decode)

theorem normFields (boot : MachineState) (sa : Salt) (target : Nat)
    (pick : Uniform2752.Digest.pick mark a = some p) :
    FieldsAt ((ownerStart boot sa a p target).setPC 0x69cc) p := by
  obtain ⟨args,digest⟩ := pay_args boot sa a p
  have coords := Stores.decoded' (t := SignerLog.Scan.TargetStages.pay boot sa a p) rfl rfl
    (paid_decode boot sa a p).1 args pick digest
  apply SignerLog.Scan.OfferWire.fields coords
  intro x hx
  unfold Attached.Route.Fields at hx
  simp only [ownerStart,SignerLog.Scan.TargetStages.install,MachineState.getMem_setPC,MachineState.writeWords]
  iterate 3 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hx (by decide))]

theorem normTable (tab : Signer.HalfDecode.Table boot) (sa : Salt) (a : BitVec 256)
    (p : Place) (target : Nat) :
    Signer.HalfDecode.Table ((ownerStart boot sa a p target).setPC 0x69cc) := by
  apply tab.preserve
  intro x cell
  obtain ⟨lo,hi⟩ := cell.bounds
  simp only [ownerStart,SignerLog.Scan.TargetStages.install,MachineState.getMem_setPC,MachineState.writeWords]
  iterate 3 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd lo (by decide))]
  refine Eq.trans (Stores.attached_frame' (t := SignerLog.Scan.TargetStages.pay boot sa a p) rfl rfl
    (paid_decode boot sa a p).1 x ?_) ?_
  · refine ⟨by unfold Alias29.Images.Fields.Outside; omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      first | exact absurd lo (by decide) | exact absurd hi (by decide)
  · simp only [SignerLog.Scan.TargetStages.pay,MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.writeWords]
    iterate 6 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd lo (by decide))]

theorem normPosition (f : FieldsAt s p) : Position s := by
  unfold Position
  rw [f.pos]
  exact (SignerLog.Keys.pos_lt p).trans (by decide)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed

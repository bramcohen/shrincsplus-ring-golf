import SignLogA5ReachChild2752

/-! Reload a suspended bucket before its next scan. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Attached.Route (height)
open RiscvZkvm.Rv64
open ShrincsGolf ShrincsGolf.Riscv
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

variable {x : Paid} {h : Height} {a : MachineState}

theorem reloadTurn (bucket : Bucket x h a) : OnResume x h a := by
  rintro s b m ⟨A,c,L,u,n,run,stable,sp,state,small,draw,rfl,rfl⟩ held fr
  obtain ⟨fu,num,pads⟩ := stableFrame fr stable sp
  have tail := bucket (held.quiet stable.quiet stable.quiet) fu state small draw
  unfold minimal at tail
  apply Turn.prepend tail run num pads le_rfl
  unfold ordinary
  omega

theorem fromBucket (eq : h = height x.p) (tip : OnTip x h a) (bucket : Bucket x h a) :
    Remaining x h a :=
  seekCases (reloadTurn bucket) tip (indexed eq bucket)

#print axioms reloadTurn
#print axioms fromBucket
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical

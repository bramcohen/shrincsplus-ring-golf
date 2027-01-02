import SignLogOwnerPhysical2752
import SignLogOwnerReferenceCarry2752
import SignLogS11Owner2752

/-! See SignLogOwnerRows2752.md. -/
noncomputable section
namespace Alias29.U2752.InstalledRows
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest (extend)
open Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open Alias29.U2752.Signer.Scan.Attached.Route (height)
open Alias29.U2752.SignerLog.Scan.TargetStages (S LaunchSupply)
open Uniform2752.GiveUp.LogRows (header drawSplit)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Inputs number Atom ReadsAtoms)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel.OwnerLayer (fixedPorts)
open Uniform2752.CountScreen (newCT)

theorem physicalNumber (H : Height) (L : Inputs)
    (hw : H.count = 16 ∨ H.count = 32 ∨ H.count = 64) :
    number hw L = fixedPorts L H := by
  cases H <;> rfl

theorem physicalOwners (sk : SecretKey) (m : Message) : OwnerRows sk m := by
  intro D _ one u pair top sa a p pick reach
  have paths : LaunchSupply sk m := .of_returned fun g y pairEq =>
    (LogCap.BootProof.topAgreement sk m g y pairEq).returned
  obtain ⟨tree,ret⟩ := (LogCap.BootProof.topAgreement sk m _ _ top).returned
  let c : Fin (newCT 0) := ⟨((S sk m sa a).r1 (extend D ∅ u) p).2.2,
    SignerLog.Scan.TargetStages.Carry.ownerReferenceBound paths top reach⟩
  obtain ⟨L,prepare⟩ :=
    SignerLog.Scan.TargetStages.Isolated.actualReady ret top pick sa c
  have width : (height p).count = 16 ∨ (height p).count = 32 ∨ (height p).count = 64 := by
    cases height p <;> decide
  let hdr := header (p := p) (i := 0) (fun _ => one _ rfl)
  refine ⟨(height p).count,width,L,c,?_⟩
  rw [physicalNumber (height p) L width]
  refine fun v good ok => ?_
  let z := ((drawSplit hdr.draw).equiv v).1
  let f := mask p (raw (i := 0) (p := p) u v)
  have read : ReadsAtoms p f (z ∘ Atom.cell hdr one) := cell_read hdr one u v
  have ready := prepare f (Signer.Scan.RingRows.Twin.installedOutside (p := p) u v)
    (Atom.cell hdr one) z read good ok
  have start := (ret.initialIssue top).2.1
  have launchEq := (SignerLog.Scan.TargetStages.Carry.launch_eq
    (i := 0) (p := p) sk m u v).trans start.launch_eq.1
  rw [← launchEq] at ready
  exact ready

#print axioms physicalNumber
#print axioms physicalOwners
end Alias29.U2752.InstalledRows
end

import SignLogUpperStartup2752
import SignLogUpperRecorded2752

/-! See SignLogOwnerReferenceCarry2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Carry
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows (Reached)

variable {sk : SecretKey} {m : Message} {sa : Salt} {a : BitVec 256}
    {p : Place} {h : Hash} {pair : Node × Node}

theorem ownerReferenceBound (paths : LaunchSupply sk m)
    (top : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (reach : Uniform2752.GiveUp.LogRows.Reached 0 p (S sk m sa a) h) :
    ((S sk m sa a).r1 h p).2.2 < newCT 0 := by
  obtain ⟨tree,ready⟩ := paths h pair top
  exact recordBoundEvery p .ht0 (.branch p.2) (fun x => (x,p.2)) 0 p.1 rfl rfl
    ((S sk m sa a).r2 h p).2.2 ready (reach.first (by decide))

#print axioms ownerReferenceBound
end Alias29.U2752.SignerLog.Scan.TargetStages.Carry
end

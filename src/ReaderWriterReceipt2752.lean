import ReaderWriterScan2752
import SignLogSelectedWitness2752
import SignLogCapIssueTyped2752
import SignLogCapIssuePacked2752
import SignCallFloor2752

/-! Preserve one physical callback through the packed output.
See R9aWriter2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue.Writer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.Signer.Scan.PathWire.Selected (Offer Tail witness)
open Alias29.U2752.Signer.Scan.PathWire (observed)
open Alias29.U2752.LogCap (tailEntry)
open SignerLog.History (im)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {z s y T : MachineState} {h : Hash} {k : Fin 4} {r : ℕ}
    {sa : Salt} {sig : Wire.Sig2752 k}

theorem stored_output (run : Arrived z h T) (halt : Issued.Halt im T)
    (atY : Arrived z h y) (typed : TypedSig y k sig) :
    readOutput sub.sizes sub.layout .sign T = Wire.pack sig := by
  obtain ⟨u,reach,stop,out⟩ := typed.halt h
  have tail := atY.peel run halt
  have endAt : Issued.Path h im True (fun v => v = u) y :=
    reach.continueWith (.next rfl)
  have eq : T = u := tail.halt_post halt endAt (fun v e => e ▸ stop)
  rwa [eq]

theorem from_offer (run : Arrived z h T) (halt : Issued.Halt im T)
    (atY : Arrived z h y) (f : Offer s y k r h sa) :
    ∃ path : Signer.Scan.OwnerCodec.Path k,
      Tail k r (observed k r s) y path ∧
      TypedSig y k (f.ok.head.attach path) ∧
      readOutput sub.sizes sub.layout .sign T = Wire.pack (f.ok.head.attach path) ∧
      Signer.IssueWire.wire.salt (readOutput sub.sizes sub.layout .sign T) = sa := by
  obtain ⟨path,typed,_,field,tail⟩ := witness f
  have ty : TypedSig y k (f.ok.head.attach path) := typed
  have packed := stored_output run halt atY ty
  refine ⟨path,tail,ty,packed,?_⟩
  rw [packed]
  apply ZMod.val_injective
  exact (Wire.pack_salt (f.ok.head.attach path)).trans field

theorem from_result {sk : SecretKey} {m : Message} {buf : Bytes 2752}
    (boot : SignFloor.BootGoal)
    (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some buf) :
    ∃ T tree mark s, Arrived (tailEntry sk m) h T ∧ Issued.Halt im T ∧
      readOutput sub.sizes sub.layout .sign T = buf ∧
      Arrived (tailEntry sk m) h s ∧ LogCap.Ready (tailEntry sk m) tree h mark 0 0 s := by
  have result : (evalWithAnswerFn h (sub.run .sign (sk,m))).output = some buf := by
    simpa only [machinePrograms,evalWithAnswerFn_map] using out
  have ok : (evalWithAnswerFn h
      (Riscv.execute im CYCLE_LIMIT (tailEntry sk m))).exit = .success := by
    apply (sub.run_output_isSome_iff h .sign (sk,m)).mp
    exact congrArg Option.isSome result
  obtain ⟨tree,mark,s,front,ready⟩ := SignFloor.toScan (boot sk m h) ok
  obtain ⟨run,halt⟩ := evaluated ok
  exact ⟨_,tree,mark,s,run,halt,Option.some.inj
    ((sub.run_output_of_success h .sign (sk,m) ok).symm.trans result),front,ready⟩

#print axioms stored_output
#print axioms from_offer
#print axioms from_result
end Alias29.U2752.SignerLog.CapIssue.Writer

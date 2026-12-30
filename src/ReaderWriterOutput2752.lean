import SignLogCapIssueCaller2752
import SignLogCapIssueTyped2752

/-! Arrived is unbounded. Presence at CYCLE_LIMIT ties the actual
output to the typed return. See ReaderActiveWriter2752. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem TypedSig.output {s : MachineState} {k : Fin 4} {w : Wire.Sig2752 k}
    {pg : Programs sub.sizes} {sk : SecretKey} {m : Message} {h : Hash}
    (typed : TypedSig s k w)
    (arr : Arrived (initialState sub .sign (sk,m)) h s)
    (same : pg .sign (sk,m) = machinePrograms sub .sign (sk,m))
    (present : (evalWithAnswerFn h (pg .sign (sk,m))).isSome = true) :
    evalWithAnswerFn h (pg .sign (sk,m)) = some (Wire.pack w) := by
  obtain ⟨T,tail,halt,out⟩ := typed.halt h
  have path := arr.trans tail
  have det := Issued.Path.sound (P := fun v => v = T) path
    (fun v hv => ⟨hv.symm ▸ halt,hv⟩) CYCLE_LIMIT
  rw [same,machinePrograms,evalWithAnswerFn_map,Submission.run_output_eq] at present ⊢
  dsimp only at present ⊢
  split at present
  · rename_i ok
    rw [if_pos ok]
    exact congrArg some ((congrArg (readOutput sub.sizes sub.layout .sign) (det.1 ok)).trans out)
  · contradiction

#print axioms TypedSig.output
end Alias29.U2752.SignerLog.CapIssue

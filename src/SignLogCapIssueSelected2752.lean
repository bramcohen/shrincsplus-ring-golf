import SignLogCapIssueSalt2752
import SignLogCapIssueHalt2752
import SignLogCapIssueSearchLoop2752

/-! The selected continuation (trace spec, "Bounded composition for PaidHalt", on
bramcohen/w2-installed-grid). The typed return reaches a successful halt T whose output
is the packed signature (`TypedSig.halt`). Its salt is the stored one (`TypedSig.salt`). Given
acceptance by the verifier, `Result.of_pack` gives PaidHalt's Result at T. Verification
stays a named premise: this is where the transcription stops. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.LogCap
open Alias29.Contest
set_option autoImplicit false

variable {z y : MachineState} {h : Hash} {n : ℕ} {m : Message} {pk : PublicKey}
    {k : Fin 4} {sig : Wire.Sig2752 k}

/-- H of the trace spec. -/
def HaltResult (z : MachineState) (h : Hash) (m : Message) (pk : PublicKey) (n : ℕ)
    (v : MachineState) : Prop :=
  Issued.Halt SignerLog.History.im v ∧
    Result z h m pk n (readOutput sub.sizes sub.layout .sign v)

theorem selected_result (typed : TypedSig y k sig)
    (lo : y.getMem 0x70000 = BitVec.ofNat 64 (salt z h n).val)
    (hi : y.getMem 0x70008 = BitVec.ofNat 64 ((salt z h n).val / 2^64))
    (pad : y.getMem 0x70010 = 0)
    (ok : (evalWithAnswerFn h (images2752.run .verify (m,pk,Wire.pack sig))).output = some ()) :
    Issued.Path h SignerLog.History.im True (HaltResult z h m pk n) y := by
  obtain ⟨T,arr,halt,out⟩ := typed.halt h
  exact path_cont arr (.next ⟨halt,Result.of_pack out.symm (typed.salt lo hi pad) ok⟩)

#print axioms selected_result
end Alias29.U2752.SignerLog.CapIssue

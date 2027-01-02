import SignLogCapIssueOutput2752
import SignLogCapIssueExecute2752

/-! From verification of concrete bytes to the suffix at the actual digest.
See SignLogCapIssueRows2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.IssueWire (wire)
open Alias29.Contest
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {h : Hash} {m : Message} {pk : PublicKey} {buf : Bytes 2752}

private theorem verify_success (subm : Submission) (x : ShrincsGolf.Input subm.sizes .verify)
    (ok : (evalWithAnswerFn h (subm.run .verify x)).output = some ()) :
    (evalWithAnswerFn h (execute (subm.image .verify) CYCLE_LIMIT
      (initialState subm .verify x))).exit = .success := by
  rw [Submission.run_output_eq] at ok
  dsimp only at ok
  split at ok
  · assumption
  · contradiction

private theorem from_reader (kg sg im : Image) (fits : im.byteSize < MAX_PROGRAM_BYTES)
    (front : CodeAt im 4096#64 (SaltReader.code 0 64 64 28 ++ VerifyDigest.code))
    (done : (evalWithAnswerFn h (execute im CYCLE_LIMIT
      (initialState (submission kg sg im) .verify (m,pk,buf)))).exit = .success)
    (s : MachineState)
    (run : SaltReader.Done im (initialState (submission kg sg im) .verify (m,pk,buf)) s
      (SaltReader.code 0 64 64 28) (wire.salt buf)) :
    Issued.Path h im False (Issued.Halt im)
      (VerifyDigest.after s (h (Issued.SplitSalt.ask m (wire.salt buf)))) := by
  let input : ShrincsGolf.Input size .verify := (m,pk,buf)
  have pc := initialState_pc (submission kg sg im) .verify input
  have prog : CodeAt im (initialState (submission kg sg im) .verify input).pc
      (SaltReader.code 0 64 64 28 ++ VerifyDigest.code) := pc.symm ▸ front
  have mem := run.mem
  have start : VerifyDigest.Ready im input (wire.salt buf) s :=
    VerifyDigest.Ready.of_initial kg sg input fits (run.next prog) ⟨run.lo,run.hi⟩
      (fun p _ _ => by rw [MachineState.getMem,mem]; rfl)
  exact after_query (run.steps.trans start.call.prep) start.call.atHash done

theorem suffix_of_verify
    (ok : (evalWithAnswerFn h (images2752.run .verify (m,pk,buf))).output = some ()) :
    Suffix h m pk buf (h (Issued.SplitSalt.ask m (wire.salt buf))) := by
  intro s run _
  have front : CodeAt Verifier.image 4096#64
      (SaltReader.code 0 64 64 28 ++ VerifyDigest.code) :=
    CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl
  exact from_reader (m := m) (pk := pk) (buf := buf) Keygen.Image2752.image
    SignerLog.image Verifier.image Verifier.valid.1 front
    (verify_success images2752 (m,pk,buf) ok) s run

theorem suffix_of_salt {z : MachineState} {n : ℕ} (hn : n < 2^25)
    (loaded : Uniform2752.Loop.Loaded z m)
    (same : wire.salt buf = salt z h n)
    (ok : (evalWithAnswerFn h (images2752.run .verify (m,pk,buf))).output = some ()) :
    Suffix h m pk buf (h (SaltWire.index z h (2^25-(n+1)))) := by
  have eq : Issued.SplitSalt.ask m (wire.salt buf) = SaltWire.index z h (2^25-(n+1)) := by
    rw [same]
    exact Uniform2752.Loop.nonce_index loaded (by decide : 2^25 ≤ 2^64) h n hn
  rw [← eq]
  exact suffix_of_verify ok

#print axioms suffix_of_verify
#print axioms suffix_of_salt
end Alias29.U2752.SignerLog.CapIssue

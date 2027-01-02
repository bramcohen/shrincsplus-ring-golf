import IssuedPaths
import SignLogCapIssueOutput2752
import WirePackSalt
import SignLogCapIssue2752
import SignLogCapIssueSegment2752
import SignLogCapRows2752

namespace Alias29.U2752.SignerLog.CapIssue
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

section
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleSpec RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
variable {im : Image} {s t : MachineState} {h : Hash} {n k c : ℕ} {q : Query}

theorem path_of_success (ok : (evalWithAnswerFn h (execute im n s)).exit = .success) :
    Issued.Path h im False (Issued.Halt im) s := by
  induction n generalizing s with
  | zero => simp [execute] at ok
  | succ n ih =>
    have full := ok
    simp only [execute] at ok
    split at ok
    · simp at ok
    · rename_i op
      split at ok
      · rename_i valid
        simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
        rw [execute_hash n op valid.1 valid.2,evalWithAnswerFn_bind,evalWithAnswerFn_map] at full
        exact .hash ⟨op,valid.1,valid.2,rfl⟩ (ih (s := writeHash s (h (hashInput s))) full)
      · split at ok
        · rename_i mode
          by_cases code : s.getReg .x10 = 0#64
          · exact .next ⟨op,mode,code⟩
          · simp [code] at ok
        · simp at ok
    · rename_i i _ op
      split at ok
      · simp at ok
      · rename_i u step
        rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure] at ok
        exact .steps (.step op step (.refl u)) (ih (s := u) ok)

theorem after_steps (pre : Steps im s k c t)
    (ok : (evalWithAnswerFn h (execute im n s)).exit = .success) :
    ∃ fuel, (evalWithAnswerFn h (execute im fuel t)).exit = .success := by
  induction pre generalizing n with
  | refl => exact ⟨n,ok⟩
  | step op step _ ih =>
    cases n with
    | zero => simp [execute] at ok
    | succ n =>
      rw [execute_ordinary n op step,evalWithAnswerFn_map] at ok
      exact ih (n := n) ok

theorem after_query (pre : Steps im s k c t) (call : Issued.QueryAt im q t)
    (ok : (evalWithAnswerFn h (execute im n s)).exit = .success) :
    Issued.Path h im False (Issued.Halt im) (writeHash t (h q)) := by
  obtain ⟨fuel,run⟩ := after_steps pre ok
  cases fuel with
  | zero => simp [execute] at run
  | succ n =>
    rw [execute_hash n call.op call.mode call.valid,evalWithAnswerFn_bind,
      evalWithAnswerFn_map,call.input] at run
    exact path_of_success (n := n) run
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.IssueWire (wire)
open Alias29.Contest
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
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest
open Signer.IssueWire (wire)
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {z : MachineState} {h : Hash} {n : ℕ} {m : Message} {pk : PublicKey}
    {buf : Bytes 2752} {k : Fin 4} {sig : Wire.Sig2752 k}

theorem salt_of_field (data : Wire.pack sig = buf)
    (field : sig.salt.val = (salt z h n).val) : wire.salt buf = salt z h n := by
  subst buf
  apply ZMod.val_injective
  exact (Wire.pack_salt sig).trans field

theorem packed_output (loaded : Uniform2752.Loop.Loaded z m) (hn : n < 2^25)
    (data : Wire.pack sig = buf) (field : sig.salt.val = (salt z h n).val)
    (ok : (evalWithAnswerFn h (images2752.run .verify (m,pk,Wire.pack sig))).output = some ()) :
    wire.salt buf = salt z h n ∧ Suffix h m pk buf (h (SaltWire.index z h (2^25-(n+1)))) := by
  subst buf
  have same := salt_of_field (sig := sig) rfl field
  exact ⟨same,suffix_of_salt hn loaded same ok⟩
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.LogCap
open Alias29.Contest
open SignerLog.History (im)
open Signer.IssueWire (wire)
open Uniform2752.GiveUp.Phys (selectPhys)
open Signer.Scan (reply Paying)
attribute [local irreducible] SaltWire.index SaltWire.hide

def Result (z : MachineState) (h : Hash) (m : Message) (pk : PublicKey) (n : ℕ)
    (buf : Bytes 2752) : Prop :=
  (∃ y, buf = wire.pack (salt z h n,y)) ∧
    (evalWithAnswerFn h (sub.run .verify (m,pk,buf))).output = some ()

def PaidHalt (z : MachineState) (h : Hash) (m : Message) (pk : PublicKey) (top : Top) : Prop :=
  ∀ n < 2^25, ∀ k < 15, ∀ tree mark fs s, top tree mark → Arrived z h s →
    ScanAt z tree h mark fs (2^25-(n+1)) (15-(k+1)) s →
    let i := 2^25-(n+1)
    let a := h (SaltWire.index z h i)
    ∀ p, selectPhys mark fs a = some p → ∀ u, Paying s u i a p →
      ∀ r c, Steps im (reply s a) r c u → c ≤ 413 →
        ¬ Reaches u h (Cut (Ready z tree h mark) (2^25-n) (15-k)) →
        ∀ t, Arrived u h t → Issued.Halt im t →
          Result z h m pk n (readOutput sub.sizes sub.layout .sign t)

variable {z : MachineState} {h : Hash} {n : ℕ} {m : Message} {pk : PublicKey}
    {buf : Bytes 2752} {top : Top}

theorem Result.of_pack {k : Fin 4} {sig : Wire.Sig2752 k} (data : Wire.pack sig = buf)
    (field : sig.salt.val = (salt z h n).val)
    (ok : (evalWithAnswerFn h (images2752.run .verify (m,pk,Wire.pack sig))).output = some ()) :
    Result z h m pk n buf := by
  subst buf
  have same := salt_of_field (sig := sig) rfl field
  refine ⟨⟨Signer.IssueWire.layout.payload (Wire.pack sig),?_⟩,ok⟩
  rw [← same]
  exact (Signer.IssueWire.layout.rebuild _).symm

theorem Result.salt_eq (out : Result z h m pk n buf) : wire.salt buf = salt z h n := by
  obtain ⟨y,rfl⟩ := out.1
  exact wire.stamped (salt z h n) (salt z h n,y)
end

end Alias29.U2752.SignerLog.CapIssue

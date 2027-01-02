import SignLogImage2752
import SignIssueWire2752
import Alias29ColumnContest
import SignLogCapIssueCaller2752

namespace Alias29.U2752.SignerLog.CapIssue
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

section
open ShrincsGolf OracleComp
open Alias29.Contest (machinePrograms)
open Signer.IssueWire (wire accepts)
def Statement : Prop :=
  ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey),
    (evalWithAnswerFn h (sub.run .keygen sk)).output = some pk →
    Issued.Signing sub wire h sk m (Issued.SplitSalt.ask m) (accepts h m pk) (2^25) 15

theorem parsed (cert : Statement) {h : Hash} {sk : SecretKey} {m : Message}
    {pk : PublicKey} {buf : Bytes sub.sizes.signature}
    (key : (evalWithAnswerFn h (sub.run .keygen sk)).output = some pk)
    (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some buf) :
    Issued.Parsed wire h (Issued.SplitSalt.ask m) (accepts h m pk) buf := by
  apply (cert h sk m pk key).parsed
  simpa only [machinePrograms,evalWithAnswerFn_map] using out

theorem verified (cert : Statement) {C : Nat}
    (cycles : sub.VerificationCycles C) (room : C < CYCLE_LIMIT) :
    ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey) (buf : Bytes sub.sizes.signature),
      (evalWithAnswerFn h (sub.run .keygen sk)).output = some pk →
      (evalWithAnswerFn h (sub.run .sign (sk,m))).output = some buf →
      (evalWithAnswerFn h (sub.run .verify (m,pk,buf))).output.isSome = true :=
  Issued.verify_sign (s := sub) wire Issued.SplitSalt.ask accepts cert
    Signer.IssueWire.verify cycles room
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.LogCap
open Alias29.Contest
open SignerLog.History (im)
open Uniform2752.GiveUp.Phys (selectPhys)
open Signer.Scan (reply Paying)
def Starts (continuation : MachineState → Hash → Message → PublicKey → Top → Prop) : Prop :=
  ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey),
    (evalWithAnswerFn h (sub.run .keygen sk)).output = some pk →
    let z := initialState sub .sign (sk,m)
    ∃ top, Boot z h top ∧ continuation z h m pk top

theorem issue (paths : Starts Paid) : Statement := by
  intro h sk m pk key
  obtain ⟨top,start,paid⟩ := paths h sk m pk key
  exact signing (top := top) start.path paid

def Visits (z : MachineState) (h : Hash) (m : Message) (pk : PublicKey) (top : Top) : Prop :=
  ∀ n < 2^25, ∀ k < 15, ∀ tree mark fs s, top tree mark → Arrived z h s →
    ScanAt z tree h mark fs (2^25-(n+1)) (15-(k+1)) s →
    let i := 2^25-(n+1)
    let a := h (SaltWire.index z h i)
    ∀ p, selectPhys mark fs a = some p → ∀ u, Paying s u i a p →
      ∀ r c, Steps im (reply s a) r c u → c ≤ 413 →
        ∃ t, Arrived u h t ∧ Returned z tree h m pk mark fs n k p a t

theorem issue_of_visits (w : Windows im) (visits : Starts Visits) : Statement := by
  apply issue
  intro h sk m pk key
  obtain ⟨top,start,visit⟩ := visits h sk m pk key
  exact ⟨top,start,paid_paths w visit⟩
end

end Alias29.U2752.SignerLog.CapIssue

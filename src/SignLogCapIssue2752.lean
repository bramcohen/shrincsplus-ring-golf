import SignLogCapIssueStatement2752
import SignLogCapIssueCaller2752

/-! A single tree relation links the boot and all payments for this key.
See SignLogCapIssue2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.LogCap
open Alias29.Contest
open SignerLog.History (im)
open Uniform2752.GiveUp.Phys (selectPhys)
open Signer.Scan (reply Paying)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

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

#print axioms issue
#print axioms issue_of_visits
end Alias29.U2752.SignerLog.CapIssue

import SignLogCapIssue2752
import SignLogCapIssueSegment2752
import SignLogCapRows2752

/-! Reuse the physical row budgets, asking for output only on a final success.
See SignLogCapIssueRows2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.LogCap
open Alias29.Contest
open SignerLog.History (im)
open Signer.IssueWire (wire accepts)
open Uniform2752.GiveUp.Phys (selectPhys)
open Signer.Scan (reply Paying)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.index SaltWire.hide

def RowSupply (z : MachineState) (h : Hash) (top : Top) : Prop :=
  ∀ tree mark, top tree mark → ∀ i j u, Pay z tree h mark i j u →
    Rows im h (Cut (Ready z tree h mark) (i+1) (j+1)) u

def FinalOutput (z : MachineState) (h : Hash) (m : Message) (pk : PublicKey) (top : Top) : Prop :=
  ∀ n < 2^25, ∀ k < 15, ∀ tree mark fs s, top tree mark → Arrived z h s →
    ScanAt z tree h mark fs (2^25-(n+1)) (15-(k+1)) s →
    let i := 2^25-(n+1)
    let a := h (SaltWire.index z h i)
    ∀ p, selectPhys mark fs a = some p → ∀ u, Paying s u i a p →
      ∀ r c, Steps im (reply s a) r c u → c ≤ 413 →
        ¬ Reaches u h (Cut (Ready z tree h mark) (2^25-n) (15-k)) →
        ∀ t, Arrived u h t → Issued.Halt im t →
          wire.salt (readOutput sub.sizes sub.layout .sign t) = salt z h n ∧
          Suffix h m pk (readOutput sub.sizes sub.layout .sign t) a

theorem paid_rows {z : MachineState} {h : Hash} {m : Message} {pk : PublicKey} {top : Top}
    (rows : RowSupply z h top) (last : FinalOutput z h m pk top) :
    Paid z h m pk top := by
  intro n hn k hk tree mark fs s ok past d i a p sel u pay r c run cap
  have start := past.scan d run
  have part := (rows tree mark ok (2^25-(n+1)) (15-(k+1)) u
    ⟨fs,s,p,d,sel,pay⟩).exact_cost
  rw [show 2^25-(n+1)+1 = 2^25-n by omega,show 15-(k+1)+1 = 15-k by omega] at part
  refine first_cut part ?_ ?_
  · rintro v reached (again | closed)
    · exact .next (.inl ⟨start.trans reached,tree,mark,ok,again⟩)
    · exact rejectPath closed.2
  · intro no t reached halt
    obtain ⟨same,tail⟩ := last n hn k hk tree mark fs s ok past d p sel u pay r c run cap
      no t reached halt
    exact .next (.inr (output halt same tail))

#print axioms paid_rows
end Alias29.U2752.SignerLog.CapIssue

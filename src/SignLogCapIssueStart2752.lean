import SignLogCapIssueRows2752
import SignLogCapIssueKey2752

/-! See SignLogCapIssueRows2752.md for the key split. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.LogCap
open Signer.TopTokens (mark)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def PairRows (z : MachineState) (h : Hash) (m : Message) (p : Node × Node) : Prop :=
  ∃ tree, Ready z tree h (mark p) 0 0 (atScan z h) ∧
    RowSupply z h (fun t a => t = tree ∧ a = mark p) ∧
    FinalOutput z h m (packetKey h p) (fun t a => t = tree ∧ a = mark p)

theorem issue_key_rows {b : Keygen.Budget}
    (run : ∀ sk, Keygen.Local sub b KeygenTie.plan sk) (fits : b.bound < CYCLE_LIMIT)
    (noneFound : ∀ sk m h, evalWithAnswerFn h (Top.root Top.scanFull sk) = none →
      TopMiss (initialState sub .sign (sk,m)) h)
    (found : ∀ sk m h p, evalWithAnswerFn h (Top.root Top.scanFull sk) = some p →
      PairRows (initialState sub .sign (sk,m)) h m p) : Statement := by
  apply issue
  intro h sk m pk key
  cases pair : evalWithAnswerFn h (Top.root Top.scanFull sk) with
  | none =>
    refine ⟨fun _ _ => False,.inl (noneFound sk m h pair),?_⟩
    intro n hn k hk tree a fs s bad
    exact False.elim bad
  | some p =>
    obtain ⟨tree,start,rows,last⟩ := found sk m h p pair
    rw [pair_key (run sk) fits key pair]
    exact ⟨fun t a => t = tree ∧ a = mark p,.inr ⟨tree,mark p,⟨rfl,rfl⟩,start⟩,
      paid_rows rows last⟩

#print axioms issue_key_rows
end Alias29.U2752.SignerLog.CapIssue

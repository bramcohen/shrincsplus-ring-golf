import SignLogCapIssueBoot2752
import SignLogCapIssueOutput2752
import SignLogCapExit2752

/-! See docs/reduction/SignLogCapIssueLoop2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.LogCap
open Alias29.Contest
open SignerLog.Refusal (Row)
open SignerLog.Scan (Both SavedFor failedStage)
open SignerLog.History (im)
open Signer.IssueWire (wire accepts)
open Uniform2752.GiveUp.Phys (selectPhys)
open Signer.Scan (reply Paying)
open Uniform2752.Digest (Place Mark)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {z s t tree u : MachineState} {h : Hash} {top : Top} {mark : Mark}
    {fs : Uniform2752.Loop.History Place} {p : Place} {f : Stage} {n k : ℕ}
    {m : Message} {pk : PublicKey} {a : BitVec 256}

theorem Arrived.trans (past : Arrived z h u) (tail : Arrived u h t) : Arrived z h t := by
  refine past.bind ?_
  rintro _ rfl
  exact tail

theorem savedFor (d : SavedFor s p f) (mem : ∀ x, t.getMem x = s.getMem x) :
    SavedFor t p f := by
  cases f <;> simp only [SavedFor,mem] <;> exact d

def Returned (z tree : MachineState) (h : Hash) (m : Message) (pk : PublicKey)
    (mark : Mark) (fs : Uniform2752.Loop.History Place) (n k : ℕ) (p : Place)
    (a : BitVec 256) (t : MachineState) : Prop :=
  (∃ row : Row, (t.pc = row.caller ∧ t.getReg .x10 = 4) ∨
    (Back z tree h mark fs (2^25-(n+1)) (15-(k+1)) p row t ∧ t.getReg .x10 = 0)) ∨
  (Issued.Halt im t ∧ wire.salt (readOutput sub.sizes sub.layout .sign t) = salt z h n ∧
    Suffix h m pk (readOutput sub.sizes sub.layout .sign t) a)

theorem Returned.path (w : Windows im) (ok : top tree mark) (past : Arrived z h u)
    (hn : n < 2^25) (hk : k < 15)
    (d : ScanAt z tree h mark fs (2^25-(n+1)) (15-(k+1)) s)
    (run : Arrived u h t) (out : Returned z tree h m pk mark fs n k p a t) :
    Issued.Path h im True (fun v => ready z h top n k v ∨
      Issued.Issue sub wire (accepts h m pk) (salt z h n) a v) u := by
  refine run.continueWith ?_
  rcases out with ⟨row,status⟩|⟨halt,same,tail⟩
  · rcases status with ⟨pc,four⟩|⟨back,zero⟩
    · obtain ⟨v,steps,endpc,_⟩ := caller_four row t pc four
      exact .steps steps (rejectPath endpc)
    obtain ⟨v,steps,endpc,sp,mem⟩ := caller_zero row t back.pc zero
    have site : Scan.FailureAt' v p (failedStage row) :=
      ⟨endpc.trans (by cases row <;> rfl),savedFor back.saved mem⟩
    have next := refusal w ok ((past.trans run).advance steps) hn hk d site (sp.trans back.base)
      (by rw [mem,back.ix,show 2^25-(n+1)+1 = 2^25-n by omega])
      (by rw [mem,back.paid]; omega) (back.both.frame fun x _ => mem x)
      (back.carry.transfer fun x _ => mem x)
    exact .steps steps (next.bind fun _ live => .next (.inl live))
  · exact .next (.inr (output halt same tail))

theorem paid_paths (w : Windows im)
    (visit : ∀ n < 2^25, ∀ k < 15, ∀ tree mark fs s, top tree mark → Arrived z h s →
      ScanAt z tree h mark fs (2^25-(n+1)) (15-(k+1)) s →
      let i := 2^25-(n+1)
      let a := h (SaltWire.index z h i)
      ∀ p, selectPhys mark fs a = some p → ∀ u, Paying s u i a p →
        ∀ r c, Steps im (reply s a) r c u → c ≤ 413 →
          ∃ t, Arrived u h t ∧ Returned z tree h m pk mark fs n k p a t) :
    Paid z h m pk top := by
  intro n hn k hk tree mark fs s ok past d i a p sel u pay r c run le
  obtain ⟨t,reach,result⟩ := visit n hn k hk tree mark fs s ok past d p sel u pay r c run le
  exact result.path w ok (past.scan d run) hn hk d reach

end Alias29.U2752.SignerLog.CapIssue

import SignLogCapIssueLoop2752
import SignLogCapFailure2752

/-! See docs/reduction/SignLogCapIssueLoop2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.LogCap
open SignerLog.Scan (Both FailureAt')
open SignerLog.History (im)
open Uniform2752.Digest (Place Mark)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {z s t tree : MachineState} {h : Hash} {top : Top} {mark : Mark}
    {fs : Uniform2752.Loop.History Place} {p : Place} {f : Stage} {n k r c : ℕ}

theorem Arrived.advance (past : Arrived z h s) (run : Steps im s r c t) : Arrived z h t := by
  refine past.bind ?_
  rintro _ rfl
  exact .steps run (.next rfl)

theorem retry (w : Windows im) (ok : top tree mark) (past : Arrived z h s)
    (d : AfterWrite (Ready z tree h mark) (2^25-n) (15-k) s) :
    Issued.Path h im True (ready z h top n k) s := by
  by_cases more : 15-k < 15
  · have first := slot_more w.slots d.pc d.base (by rw [d.paid]; exact more)
    have run := first.trans (resume_steps w rfl d.base d.hi more d.ix d.paid)
    refine .steps run ?_
    rcases guard_cut (s := Signer.Scan.restored (resumed (atResume s))) d.ok with live|closed
    · exact .next ⟨past.advance run,tree,mark,ok,live⟩
    · exact rejectPath closed.2
  · have last : (retryTarget s).pc = 0x136c := if_neg (by have := d.paid; omega)
    exact .steps (slot_steps w.slots d.pc d.base) (rejectPath last)

theorem refusal (w : Windows im) (ok : top tree mark) (past : Arrived z h t)
    (hn : n < 2^25) (hk : k < 15)
    (d : ScanAt z tree h mark fs (2^25-(n+1)) (15-(k+1)) s)
    (site : FailureAt' t p f) (base : t.getReg .x2 = 0x18d0)
    (ix : t.getMem 0x18d0 = BitVec.ofNat 64 (2^25-n))
    (paid : (t.getMem 0x18d8).toNat = 15-k) (both : Both fs t)
    (carry : Carry z tree h mark t) :
    Issued.Path h im True (ready z h top n k) t := by
  obtain ⟨_,_,v,run,pc,sp,data,mem⟩ := Scan.write site base both (by have := d.length; omega)
  refine .steps run (retry w ok (past.advance run) ?_)
  refine after_write (fs := (p,f)::fs) pc sp (by omega) ?_ ?_ ?_ ?_ data
    (carry.transfer fun x hx => mem x hx.safe)
  · exact (mem _ (fun r => absurd (history_band r) (by decide))).trans ix
  · rw [mem _ (fun r => absurd (history_band r) (by decide)),paid]
  · have := d.order
    omega
  · rw [List.length_cons,d.length]
    omega

end Alias29.U2752.SignerLog.CapIssue

import SignLogCapIssueLoop2752
import SignLogCapFailure2752
import SignLogCapIssuePrefix2752

namespace Alias29.U2752.SignerLog.CapIssue
open Alias29.U2752.LogCap
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog.Scan (Both FailureAt')
open SignerLog.History (im)
open Uniform2752.Digest (Place Mark)
open Uniform2754.Calls.Digest (Stage)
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
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog.History (im)
open KeygenPath (selfRunUntil)
variable {z s : MachineState} {h : Hash} {top : Top} {P : MachineState → Prop}

theorem Arrived.continueWith (past : Arrived z h s) (rest : Issued.Path h im True P s) :
    Issued.Path h im True P z := by
  unfold Arrived at past
  induction past with
  | next eq => exact eq.symm ▸ rest
  | steps run _ ih => exact .steps run ih
  | hash op _ ih => exact .hash op ih
  | miss bad _ | fault bad _ _ _ | stop bad _ _ _ => contradiction

theorem miss (pc : s.pc = 0x1010) (bad : s.getReg .x10 = 0) :
    Issued.Path h im True P s := by
  have code : CodeAt im 0x1010 [0x00051463,0x3580006f] :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have op : fetch im s = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch_at code 0 _ rfl s pc).trans rfl
  have step : ordinaryStep s (.base (.BNE .x10 .x0 8)) = some (s.setPC 0x1014) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true,
      bne_iff_ne, show s.getReg .x0 = 0 from rfl, pc, if_neg (not_not.mpr bad)]
    rfl
  have jump : fetch im (s.setPC 0x1014) = some (.base (.JAL .x0 0x358)) :=
    (CodeAt.fetch_at code 1 _ rfl _ rfl).trans rfl
  have run : Steps im s 2 2 (s.setPC 0x136c) := .step op step (.step jump rfl (.refl _))
  exact .steps run (rejectPath rfl)

def Boot (z : MachineState) (h : Hash) (top : Top) : Prop :=
  (∃ t, Arrived z h t ∧ t.pc = 0x1010 ∧ t.getReg .x10 = 0) ∨
  ∃ tree mark, top tree mark ∧ Ready z tree h mark 0 0
    (evalWithAnswerFn h (selfRunUntil im (fun u => u.pc = 0x1238) CYCLE_LIMIT z)).1

theorem Boot.path (boot : Boot z h top) : Issued.Path h im True (ready z h top (2^25) 15) z := by
  rcases boot with ⟨t,past,pc,bad⟩|⟨tree,mark,ok,d⟩
  · exact past.continueWith (miss pc bad)
  · have past : Arrived z h _ := stopped im h (fun u => u.pc = 0x1238) CYCLE_LIMIT z
    exact past.continueWith (.next ⟨past,tree,mark,ok,d⟩)

theorem verify (h : Hash) (m : Message) (pk : PublicKey) :
    Issued.Verify sub Signer.IssueWire.wire h m pk (Issued.SplitSalt.ask m)
      (Signer.IssueWire.accepts h m pk) :=
  Signer.IssueWire.verify h m pk
end

end Alias29.U2752.SignerLog.CapIssue

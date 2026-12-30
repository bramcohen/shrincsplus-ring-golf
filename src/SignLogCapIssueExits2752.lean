import SignLogCapExit2752
import SignLogCapIssueCut2752
import SignLogCapIssueRoute2752

/-! The caller exits of the successful trace with their endpoints kept
(logCut, zeroCut and fourPath of SignLogInstalledGridOwnerTrace2752 on
bramcohen/w2-installed-grid). These are `LogCap.failure` and the two branches of
`Back.exit` with `Reaches` in place of a FixedSegment, so the cut state and its arrival
are available against the no-cut premise. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog.Refusal (Row)
open SignerLog.Scan (Both FailureAt' SavedFor failedStage)
open SignerLog.CapIssue (Reaches)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {entry tree s : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place}

/-- logCut: the failure log reaches the cut at the incremented counters. -/
theorem failure_reaches {f : Stage}
    (w : Windows SignerLog.image) (site : FailureAt' s p f)
    (base : s.getReg .x2 = 0x18d0) (live : Active i j) (order : j ≤ i)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 (i+1)) (paid : (s.getMem 0x18d8).toNat = j+1)
    (len : fs.length = j) (both : Both fs s) (d : Carry entry tree h mark s) :
    Reaches s h (Cut (Ready entry tree h mark) (i+1) (j+1)) := by
  obtain ⟨k,cap,t,run,pc,sp,ok,mem⟩ :=
    SignerLog.Scan.write site base both (by have := live.1; omega)
  have ix' : t.getMem 0x18d0 = BitVec.ofNat 64 (i+1) :=
    (mem _ (fun r => absurd (history_band r) (by decide))).trans ix
  have paid' : (t.getMem 0x18d8).toNat = j+1 := by
    rw [mem _ (fun r => absurd (history_band r) (by decide)),paid]
  have data : Carry entry tree h mark t := d.transfer fun x hx => mem x hx.safe
  have a := after_write (fs := (p,f) :: fs) pc sp (by unfold Active at live; omega) ix' paid'
    (Nat.succ_le_succ order) (congrArg Nat.succ len) ok data
  obtain ⟨e,arr,cut⟩ := SignerLog.CapIssue.AfterWrite.reaches w a
  exact ⟨e,.steps run arr,cut⟩

/-- zeroCut: a zero status at the caller reaches the cut. -/
theorem Back.zero_reaches {r : Row} (d : Back entry tree h mark fs i j p r s)
    (w : Windows SignerLog.image) (zero : s.getReg .x10 = 0) :
    Reaches s h (Cut (Ready entry tree h mark) (i+1) (j+1)) := by
  obtain ⟨t,run,pc,sp,mem⟩ := caller_zero r s d.pc zero
  have save : SavedFor t p (failedStage r) := by
    have a := d.saved
    cases r <;> simp only [failedStage,SavedFor,mem] <;> exact a
  have point : t.pc = SignerLog.Scan.failurePC (failedStage r) :=
    pc.trans (by cases r <;> rfl)
  obtain ⟨e,arr,cut⟩ := failure_reaches w ⟨point,save⟩ (sp.trans d.base) d.live d.order
    ((mem _).trans d.ix) (by rw [mem,d.paid]) d.len (d.both.frame fun x _ => mem x)
    (d.carry.transfer fun x _ => mem x)
  exact ⟨e,.steps run arr,cut⟩

/-- fourPath: a status four at a caller rejects. -/
theorem four_path {post : MachineState → Prop} (r : Row) (pc : s.pc = r.caller)
    (four : s.getReg .x10 = 4) : Issued.Path h SignerLog.image True post s := by
  obtain ⟨t,run,tpc,_,_⟩ := caller_four r s pc four
  exact .steps run (SignerLog.CapIssue.rejectPath tpc)

#print axioms failure_reaches
#print axioms Back.zero_reaches
#print axioms four_path
end Alias29.U2752.LogCap

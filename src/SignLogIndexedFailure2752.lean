import SignLogExitLink2752
import SignLogCapFailure2752
import SignLogCapInstalled2752

/-! See docs/reduction/SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.LogCap
open SignerLog.Scan (ExitLink)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog.Scan (Both FailureAt')
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

theorem failure_exact {entry tree s : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {f : Stage}
    (site : FailureAt' s p f)
    (base : s.getReg .x2 = 0x18d0) (live : Active i j) (order : j ≤ i)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 (i+1)) (paid : (s.getMem 0x18d8).toNat = j+1)
    (len : fs.length = j) (both : Both fs s) (d : Carry entry tree h mark s) :
    Active (i+1) (j+1) → ∃ u, ExitLink SignerLog.image h s u 50 ∧
      ScanAt entry tree h mark ((p,f)::fs) (i+1) (j+1) u := by
  intro more
  obtain ⟨k,cap,t,run,pc,sp,ok,mem⟩ :=
    SignerLog.Scan.write site base both (by have := live.1; omega)
  have ix' : t.getMem 0x18d0 = BitVec.ofNat 64 (i+1) :=
    (mem _ (fun r => absurd (history_band r) (by decide))).trans ix
  have paid' : (t.getMem 0x18d8).toNat = j+1 := by
    rw [mem _ (fun r => absurd (history_band r) (by decide)),paid]
  have data : Carry entry tree h mark t := d.transfer fun x hx => mem x hx.safe
  have slots := slot_more installed.slots pc sp (by rw [paid']; exact more.1)
  have hi : i+1 ≤ 2^25 := by unfold Active at live; omega
  have resume := resume_steps installed (s := atResume t) rfl sp hi more.1 ix' paid'
  rw [guardPC,if_pos more] at resume
  refine ⟨reenter t,(ExitLink.steps (h := h) ((run.trans slots).trans resume)).weaken (by omega),?_⟩
  exact restored_scan sp ix' paid' more (Nat.succ_le_succ order) (congrArg Nat.succ len) ok data

#print axioms failure_exact
end Alias29.U2752.LogCap

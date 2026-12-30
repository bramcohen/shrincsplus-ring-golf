import SignLogCapCaller2752
import SignLogCapFailure2752

/-! See docs/reduction/SignLogCapExit2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (image)
open SignerLog.Refusal (Row)
open SignerLog.Scan (Both SavedFor failedStage)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

structure Back (entry tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : ℕ) (p : Place) (r : Row) (s : MachineState) : Prop where
  pc : s.pc = r.caller
  base : s.getReg .x2 = 0x18d0
  live : Active i j
  order : j ≤ i
  ix : s.getMem 0x18d0 = BitVec.ofNat 64 (i+1)
  paid : (s.getMem 0x18d8).toNat = j+1
  len : fs.length = j
  both : Both fs s
  carry : Carry entry tree h mark s
  saved : SavedFor s p (failedStage r)

theorem Back.exit {entry tree s : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {r : Row}
    (d : Back entry tree h mark fs i j p r s) (w : Windows image)
    (tag : s.getReg .x10 = 0 ∨ s.getReg .x10 = 4) :
    FixedSegment image h (Cut (Ready entry tree h mark) (i+1) (j+1)) s 0 54 := by
  rcases tag with zero|four
  · obtain ⟨t,run,pc,sp,mem⟩ := caller_zero r s d.pc zero
    have save : SavedFor t p (failedStage r) := by
      have a := d.saved
      cases r <;> simp only [failedStage,SavedFor,mem] <;> exact a
    have point : t.pc = SignerLog.Scan.failurePC (failedStage r) :=
      pc.trans (by cases r <;> rfl)
    exact .steps run (failure w ⟨point,save⟩ (sp.trans d.base) d.live d.order
      ((mem _).trans d.ix) (by rw [mem,d.paid]) d.len (d.both.frame fun x _ => mem x)
      (d.carry.transfer fun x _ => mem x))
  · obtain ⟨t,run,pc,_,_⟩ := caller_four r s d.pc four
    have closed := (reject w.exit h t pc).bind
      (final := Cut (Ready entry tree h mark) (i+1) (j+1)) (b' := 0) (o' := 0)
      (fun _ no => no.elim)
    exact (FixedSegment.steps run closed).weaken le_rfl (by decide)

#print axioms Back.exit
end Alias29.U2752.LogCap

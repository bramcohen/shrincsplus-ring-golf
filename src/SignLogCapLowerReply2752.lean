import SignLogCapLowerParse2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (tipPC choose)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layer} {s : MachineState} {a : BitVec 256}

def tailCost (l : Layer) : Nat := choose l 16 31 31

theorem reply_run (h : Hash) (pc : s.pc = tipPC l + 124) (ans : Answer s a) :
    ∃ t, FixedSegment SignerLog.image h (fun u => u = t) s (blocks l - 1) (tailCost l) ∧
      Parsed l t (reply l h (s.getReg .x9) (s.getMem 0x2008) a) ∧ Frame s t := by
  rcases Classical.em (l = .ht0) with rfl|more
  · obtain ⟨t,steps,out,frame⟩ := Meter.parse (l:=.ht0) pc ans
    exact ⟨t,FixedSegment.steps steps (FixedSegment.next (post := fun u => u = t) (s := t) (h := h) rfl),out,frame⟩
  obtain ⟨steps,op⟩ := second_call more pc ans
  let b := h (query (s.getReg .x9) (s.getMem 0x2008) a)
  obtain ⟨answer,frame⟩ := second_reply l ans b
  have pos : (writeHash (packet l s) b).pc = finalPC l := by
    cases l <;> first | rfl | exact (more rfl).elim
  obtain ⟨t,done,out,w⟩ := Meter.parse pos answer
  have ask : FixedSegment SignerLog.image h (fun u => u = t) (packet l s) 1 16 := by
    have price : (hashInput (packet l s)).blocks + 0 = 1 := by rw [op.input]; rfl
    rw [← price]
    refine .hash op.op op.mode op.valid ?_
    rw [op.input]
    exact .steps done (FixedSegment.next (post := fun u => u = t) (s := t) (h := h) rfl)
  have run := FixedSegment.steps steps ask
  refine ⟨t,?_,?_,frame.trans w⟩
  · cases l <;> first | exact run | exact (more rfl).elim
  · cases l <;> first | exact out | exact (more rfl).elim

#print axioms reply_run
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.Meter

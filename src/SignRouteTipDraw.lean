import SignRouteTipReduce
import TopHashReply

/-! The 30 instructions before the tip ECALL are common to all three
lower trees and HT3. Reuse the HT3 words, nonce and data spans. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.Draw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (tipPC)
open TopHash (TipReady tipState tipWords tipHeader)
open RingRows (Run)
open LowerLeaf (Exact)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {l : Layer} {s t : MachineState} {h : Hash}

private theorem prefix_at (l : Layer) : CodeAt image (tipPC l) (TopHash.code.take 31) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- The live nonce is (END - START) / 32, so this statement also
applies after previous insertions in the same frame. -/
theorem issue (pc : s.pc = tipPC l) (e : TipReady s) :
    TopHash.Call image s (tipState s (tipPC l)) 30 (tipWords s) := by
  have block := prefix_at l
  have run := symRun_reloc TopHash.tip rfl (CodeAt.sub block 0 30 (by decide)) s
    (pc.trans (BitVec.add_zero _).symm) e.valid
  rw [bv_reloc_off _ _ _ 120 (by simp [TopHash.tip.res,E.eval])] at run
  have frame : TopHash.Frame s (tipState s (tipPC l)) := by
    have mem (x : Word) (hx : Away x ∨ x = 0x2008) :
        (tipState s (tipPC l)).getMem x = s.getMem x := by
      apply memEval_frame
      simp only [TopHash.tip.res,List.mem_cons,List.not_mem_nil,or_false]
      rintro q (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
        simp only [Addr.eval,E.eval,e.src] <;> rintro rfl <;> exact absurd hx (by unfold Away; decide)
    exact ⟨SymState.regsPreserved (st := TopHash.tip.res.st) rfl s _,
      fun x hx => mem x (.inl hx),mem _ (.inr rfl)⟩
  have ports := frame.ports e.toPorts
  refine ⟨run,(CodeAt.fetch_at block 30 0x73 rfl _ rfl).trans decode_ecall,ports,?_,frame⟩
  apply hashInput_eq_mkQuery _ 0x2000 1 le_rfl _ ports.src ports.bytes (by decide) (by decide)
  intro j hj
  simp only [tipState,SymState.toState_getMem,TopHash.tip.res,memEval_cons,memEval_nil,
    Addr.eval,E.eval,e.src]
  interval_cases j <;> rfl

def answer (l : Layer) (h : Hash) (s : MachineState) :=
  reply l h (tipHeader s) (s.getMem 0x2008) (h (TopHash.packet (tipWords s)))

structure Reduced (h : Hash) (l : Layer) (s t : MachineState) : Prop where
  parsed : Parsed l t (answer l h s)
  nonce : t.getReg .x17 = TopHash.nonce s
  frame : TopHash.Frame s t

/-- Reduce the first reply at HT0 and the extra reply at HT1 and HT2.
The input tree word is still live for the following tip. -/
theorem run_exact (h : Hash) (pc : s.pc = tipPC l) (e : TipReady s) :
    ∃ t, Exact h s t (drawSteps l) (drawCycles l) (blocks l) ∧ Reduced h l s t := by
  have call := issue pc e
  let a := h (TopHash.packet (tipWords s))
  let z := writeHash (tipState s (tipPC l)) a
  have ask : Exact h (tipState s (tipPC l)) z 1 130 1 := by
    unfold z a
    rw [← call.input]
    exact .hash call.op call.ports.mode call.valid (by rw [call.input]; rfl)
  obtain ⟨ans,frame⟩ := call.answer a
  have pos : z.pc = tipPC l + 124 := by
    change tipPC l + 120 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have ready : Answer z a := ⟨ans.mode,ans.src,ans.bytes,ans.dst,ans.radix,ans.words⟩
  obtain ⟨t,path,out,after⟩ := finish_exact h pos ready
  have index : z.getMem 0x2008 = s.getMem 0x2008 := frame.tree
  have tag : z.getReg .x9 = tipHeader s := by rfl
  rw [index,tag] at out
  refine ⟨t,?_,out,(after.keep .x17 (by decide)).trans rfl,frame.trans ?_⟩
  · exact ((Exact.steps call.prep).trans (ask.trans path)).price_eq rfl rfl (by cases l <;> rfl)
  · refine ⟨?_,after.mem,after.index⟩
    intro x hx
    exact after.keep x (by simp only [TopHash.clobber,clobber,List.mem_cons,List.not_mem_nil] at hx ⊢; tauto)

theorem run (h : Hash) (pc : s.pc = tipPC l) (e : TipReady s) :
    ∃ t, Run h s t (blocks l) ∧ Reduced h l s t := by
  obtain ⟨t,path,out⟩ := run_exact h pc e
  exact ⟨t,path.ring,out⟩

#print axioms issue
#print axioms run_exact
#print axioms run
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.Draw

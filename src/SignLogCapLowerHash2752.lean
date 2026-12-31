import SignLogCapLowerReply2752
import SignRouteTipDraw

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (tipPC)
open TopHash (TipReady tipState tipWords tipHeader)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {l : Layer} {s t : MachineState} {h : Hash}

private theorem prefix_at (l : Layer) : CodeAt SignerLog.image (tipPC l) (TopHash.code.take 31) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- The live nonce is (END - START) / 32, so this statement also
applies after previous insertions in the same frame. -/
theorem issue (pc : s.pc = tipPC l) (e : TipReady s) :
    TopHash.Call SignerLog.image s (tipState s (tipPC l)) 30 (tipWords s) := by
  have block := prefix_at l
  have run := symRun_reloc TopHash.tip rfl (CodeAt.sub block 0 30 (by decide)) s
    (pc.trans (BitVec.add_zero _).symm) e.valid
  rw [bv_reloc_off _ _ _ 120 (by simp [TopHash.tip.res,E.eval])] at run
  have old := Draw.issue pc e
  exact ⟨run,(CodeAt.fetch_at block 30 0x73 rfl _ rfl).trans decode_ecall,
    old.ports,old.input,old.frame⟩

theorem draw (h : Hash) (pc : s.pc = tipPC l) (e : TipReady s) :
    ∃ t, FixedSegment SignerLog.image h (fun u => u = t) s (blocks l) (30 + tailCost l) ∧
      Draw.Reduced h l s t := by
  have call := issue pc e
  let a := h (TopHash.packet (tipWords s))
  let z := writeHash (tipState s (tipPC l)) a
  obtain ⟨ans,frame⟩ := call.answer a
  have pos : z.pc = tipPC l + 124 := by
    change tipPC l + 120 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have ready : Answer z a := ⟨ans.mode,ans.src,ans.bytes,ans.dst,ans.radix,ans.words⟩
  obtain ⟨t,path,out,after⟩ := reply_run h pos ready
  have index : z.getMem 0x2008 = s.getMem 0x2008 := frame.tree
  have tag : z.getReg .x9 = tipHeader s := by rfl
  rw [index,tag] at out
  refine ⟨t,?_,out,(after.keep .x17 (by decide)).trans rfl,frame.trans ?_⟩
  · have ask : FixedSegment SignerLog.image h (fun u => u = t)
        (tipState s (tipPC l)) (1 + (blocks l - 1)) (tailCost l) := by
      have price : (hashInput (tipState s (tipPC l))).blocks = 1 := by rw [call.input]; rfl
      rw [← price]
      refine .hash call.op call.ports.mode call.valid ?_
      rw [call.input]
      exact path
    exact (FixedSegment.steps call.prep ask).weaken (by cases l <;> decide) le_rfl
  · refine ⟨?_,after.mem,after.index⟩
    intro x hx
    exact after.keep x (by simp only [TopHash.clobber,clobber,List.mem_cons,List.not_mem_nil] at hx ⊢; tauto)

#print axioms issue
#print axioms draw
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.Meter

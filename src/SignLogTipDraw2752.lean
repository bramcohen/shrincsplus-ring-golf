import SignLogSibling2752
import SignRouteTipNext

/-! See docs/reduction/SignLogTipDraw2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open LowerFrames (tipPC seekPC cut addr w)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open TopHash (tipState tipWords tipHeader TipReady)
variable {l : Layer} {s t : MachineState}

def drawCode (l : Layer) : Walk.Blocks := [(tipPC l,TopHash.code.take 31)]

theorem draw_old (l : Layer) : Walk.Placed Signer.image (drawCode l) := by
  cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩

theorem draw_new (l : Layer) : CodeAt image (tipPC l) (TopHash.code.take 31) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

def drawCalls (l : Layer) (h : Hash) (s : MachineState) : List Query :=
  let q := TopHash.packet (tipWords s)
  q :: extraCalls l (writeHash (tipState s (tipPC l)) (h q)) (h q)

theorem draw (h : Hash) (pc : s.pc = tipPC l) (e : TipReady s) :
    ∃ t, Prefix image h (stop l) s t (Tip.drawSteps l) ∧
      TracePrefix h (stop l) s t (Tip.drawSteps l) (drawCalls l h s) ∧
      Tip.Draw.Reduced h l s t ∧ LowerFrame s t := by
  have call := Tip.Draw.issue pc e
  have ok : Walk.test (drawCode l) 30 s.pc := by rw [pc]; cases l <;> decide +kernel
  have prep := (Walk.transfer l (im := image) (draw_old l) ⟨draw_new l,trivial⟩
    ok call.prep le_rfl).2.sound h
  have go : ¬ stop l (tipState s (tipPC l)) := by
    have here : (tipState s (tipPC l)).pc = tipPC l + 120 := rfl
    unfold stop
    rw [here]
    cases l <;> decide
  have op : fetch image (tipState s (tipPC l)) = some (.base .ECALL) :=
    (CodeAt.fetch_at (draw_new l) 30 0x73 rfl _ rfl).trans rfl
  have ask := Prefix.hash (h := h) go op call.ports.mode call.valid
  have trace := TracePrefix.hash (h := h) go op call.ports.mode call.valid
  rw [call.input] at ask trace
  let a := h (TopHash.packet (tipWords s))
  let z := writeHash (tipState s (tipPC l)) a
  obtain ⟨ans,frame⟩ := call.answer a
  have pos : z.pc = tipPC l + 124 := by
    change tipPC l + 120 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have ready : Tip.Answer z a := ⟨ans.mode,ans.src,ans.bytes,ans.dst,ans.radix,ans.words⟩
  obtain ⟨t,path,qs,out,after⟩ := tip_reply h pos ready
  have index : z.getMem 0x2008 = s.getMem 0x2008 := frame.tree
  have tag : z.getReg .x9 = tipHeader s := rfl
  rw [index,tag] at out
  have full : TopHash.Frame s t := by
    apply frame.trans
    refine ⟨?_,after.mem,after.index⟩
    intro x hx
    exact after.keep x (by simp only [TopHash.clobber,Tip.clobber,List.mem_cons,
      List.not_mem_nil] at hx ⊢; tauto)
  exact ⟨t,prep.1.trans (ask.trans path),prep.2.trans (trace.trans qs),
    ⟨out,(after.keep .x17 (by decide)).trans rfl,full⟩,
    LowerFrame.of_full fun x hx => full.mem x (away_packet hx)⟩

end Alias29.U2752.SignerLog.Scan.PathWindow

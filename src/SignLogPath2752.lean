import SignLogPathWindow2752
import SignLogLowerFrame2752
import SignLogUntilPrefix2752
import SignLogSegments2752

/-! See docs/reduction/SignLogPath2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer Inputs callPC resultPC pathPC out lower Handoff revealSteps revealCycles
  advanceCost stepBound)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {l : Layer} {s : MachineState} {r k : ℕ} {p : Lower.Pairs}

private def dispatch : Layer → List (BitVec 32)
  | .ht2 => [0x00400313,0x00651463,0xedcff06f,0x00051463]
  | .ht1 => [0x00400313,0x00651463,0xd54ff06f,0x00051463]
  | .ht0 => [0x00400313,0x00651463,0xbf0ff06f,0x00051463]

private theorem loaded (l : Layer) : CodeAt image (resultPC l) (dispatch l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem taken (s : MachineState) (r : Reg) (ne : s.getReg .x10 ≠ s.getReg r) :
    ordinaryStep s (.base (.BNE .x10 r 8)) = some (s.setPC (s.pc+8)) := by
  rw [classify_sound (m := .branch .ne .x10 r 8) rfl, Micro.exec]
  simp only [CmpOp.eval,bne_iff_ne,if_pos ne]

theorem selected_both (h : Hash) (pc : s.pc = resultPC l) (hit : s.getReg .x10 = 1) :
    Steps image s 3 3 (out s (pathPC l)) ∧
      TargetStages.Issue.Prefix image h (TargetStages.stop l) s (out s (pathPC l)) 3 := by
  let u := out s (callPC l + 8)
  let v := out s (callPC l + 16)
  have code := loaded l
  have first : fetch image s = some (.base (.ADDI .x6 .x0 4)) := by
    cases l <;> exact (CodeAt.fetch_at code 0 _ rfl s pc).trans rfl
  have load : ordinaryStep s (.base (.ADDI .x6 .x0 4)) = some u := by
    change some (out s (s.pc + 4)) = _
    rw [pc,resultPC,BitVec.add_assoc]
    rfl
  have test : fetch image u = some (.base (.BNE .x10 .x6 8)) := by
    cases l <;> exact (CodeAt.fetch_at code 1 _ rfl u rfl).trans rfl
  have skip : ordinaryStep u (.base (.BNE .x10 .x6 8)) = some v := by
    rw [taken u .x6 (by change s.getReg .x10 ≠ 4; rw [hit]; decide)]
    cases l <;> rfl
  have zero : fetch image v = some (.base (.BNE .x10 .x0 8)) := by
    cases l <;> exact (CodeAt.fetch_at code 3 _ rfl v rfl).trans rfl
  have jump : ordinaryStep v (.base (.BNE .x10 .x0 8)) = some (out s (pathPC l)) := by
    rw [taken v .x0 (by change s.getReg .x10 ≠ 0; rw [hit]; decide)]
    cases l <;> rfl
  refine ⟨.step first load (.step test skip (.step zero jump (.refl _))),?_⟩
  have a : ¬ TargetStages.stop l s := by
    unfold TargetStages.stop
    rw [pc]
    cases l <;> decide
  have b : ¬ TargetStages.stop l u := by
    unfold TargetStages.stop
    rw [show u.pc = callPC l + 8 from rfl]
    cases l <;> decide
  have c : ¬ TargetStages.stop l v := by
    unfold TargetStages.stop
    rw [show v.pc = callPC l + 16 from rfl]
    cases l <;> decide
  exact ((TargetStages.Issue.Prefix.ordinary (h := h) a first load).trans
    (.ordinary b test skip)).trans (.ordinary c zero jump)

theorem selected (pc : s.pc = resultPC l) (hit : s.getReg .x10 = 1) :
    Steps image s 3 3 (out s (pathPC l)) :=
  (selected_both (fun _ => 0) pc hit).1

theorem after_dispatch_framed (a : Inputs l r k p s) (pc : s.pc = resultPC l)
    (hit : s.getReg .x10 = 1) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 684*Lower.depth (lower l) r+682 ∧
      c ≤ 699*Lower.depth (lower l) r+688 ∧ Lower.Output (lower l) r k p s t ∧ HT3.PathFrame s t := by
  let u := out s (pathPC l)
  have up : u.pc = Lower.entry (lower l) := by cases l <;> rfl
  have trail : Lower.Trail (lower l) r p u := ⟨a.trail.child,a.trail.other,a.trail.next⟩
  obtain ⟨t,n,c,run,cap,cc,res,mid⟩ := Lower.to_reveal_framed up a.base a.bound a.row a.cursor a.room
    a.left a.right trail a.table
  have here : Inside u := start (by rw [up]; cases l <;> decide)
  exact ⟨_,3+n,3+c,(selected pc hit).trans (transport here run),by omega,by omega,
    ⟨res.pc,res.base,res.strip,res.lo,res.hi,res.target,res.leafNonce,res.path,res.frame⟩,mid⟩

theorem after_dispatch (a : Inputs l r k p s) (pc : s.pc = resultPC l)
    (hit : s.getReg .x10 = 1) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 684*Lower.depth (lower l) r+682 ∧
      c ≤ 699*Lower.depth (lower l) r+688 ∧ Lower.Output (lower l) r k p s t := by
  obtain ⟨t,j,c,run,b,cost,res,mid⟩ := after_dispatch_framed a pc hit
  exact ⟨t,j,c,run,b,cost,res⟩

theorem handoff (a : Inputs l r k p s) (pc : s.pc = resultPC l)
    (hit : s.getReg .x10 = 1) :
    ∃ t n c, Steps image s n c t ∧ n ≤ stepBound l r ∧ c ≤ Attached.cycleBound l r ∧
      Handoff l r k p s t ∧ LowerFrame s t := by
  obtain ⟨u,n,c,go,cap,cc,path,mid⟩ := after_dispatch_framed a pc hit
  obtain ⟨v,t,copy,_,_,frame,_,call,out,pad⟩ := reveal_advance a path
  have pads : PathWire.SamePads s t := by
    apply (PathWire.same_of_frame mid).trans
    apply PathWire.same_of_range
    intro x lo _
    have := Attached.mark_bounds l
    exact (pad x (by rintro rfl; exact absurd lo (by decide))).trans (frame x (by omega))
  unfold stepBound Attached.cycleBound
  exact ⟨_,_,_,(go.trans copy).trans call,by omega,by omega,out,LowerFrame.handoff out pads⟩

end Alias29.U2752.SignerLog.Scan.PathWindow

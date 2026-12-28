import Uniform2752JoinRequest

/-! Interpret the two exits from have. Even a row which emits nothing
has consumed the draw, so the next seek may increase STEP safely. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinClean (scan pack)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.JoinPackets (header)
open Uniform2752.Trees (Shape)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall
open JoinNode (Node Match)
open JoinAction (slots)
open TopBatch.Next (Layout)
open TopBatch (w read)
open JoinBand (Band)
open Signer.Scan.RingRows (Run)
open TopSeek (loc)
open JoinLoop (fieldNat)
open LowerFrames (seekPC count_le count base capacity modulus)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {a : Layer} {q : Hash} {T : Tree} {f : Tree.Prepare} {p r v : Plan}
  {s t u : MachineState} {i j n m added : Nat}

theorem frame_cursor (hi : i < count a) (frame : s.getReg .x4 = w (base i)) :
    stepAt s i = fieldNat s 0 ∧ cursorAt s i = fieldNat s 1 := by
  have := count_le a
  exact ⟨(heap_field frame (by omega) 24).symm.trans (JoinPick.step_eq s),
    (heap_field frame (by omega) 28).symm.trans (JoinPick.cur_eq s)⟩

theorem finish_row (hi : i < count a) (frame : s.getReg .x4 = w (base i))
    (cov : Covered s a) (ready : Seen s a i (fieldNat s 0+1))
    (path : Run q s t n) (change : Changed p a q s t T f i n n)
    (st : JoinPick.Stable s t (start a i) (capacity a i))
    (exit : (n = 0 ∧ t.pc = seekPC a ∧ fieldNat t 0 = fieldNat s 0+1 ∧ fieldNat t 1 = 0) ∨
       (n = 1 ∧ t.pc = loc (seekPC a) 18 ∧ fieldNat t 0 = fieldNat s 0 ∧ fieldNat t 1 ≠ 0)) :
    Once a q T f i p s := by
  have reg := st.frame.trans frame
  obtain ⟨step,cur⟩ := frame_cursor hi reg
  have draws : drawsAt t i = fieldNat s 0+1 := by
    rw [drawsAt,step,cur]
    rcases exit with ⟨_,_,next,off⟩ | ⟨_,_,next,on⟩
    · rw [next,off,if_pos rfl,Nat.add_zero]
    · rw [next,if_neg on]
  refine ⟨_,t,n,Travel.write hi path st change cov (fun _ => by rw [draws];exact ready),?_⟩
  rcases exit with ⟨rfl,pc,next,_⟩ | ⟨rfl,pc,_,_⟩
  · exact .inr ⟨⟨pc,reg⟩,change.length,by rw [step,next,(frame_cursor hi frame).1]⟩
  · exact .inl (.inr ⟨pc,reg,change.length⟩)

#print axioms finish_row
end
end Alias29.U2752.JoinSweep

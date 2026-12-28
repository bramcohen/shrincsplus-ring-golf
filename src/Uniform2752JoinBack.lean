import Uniform2752JoinInnerFrame

/-! Resume a parent from a successful child. The saved cursor is zero
because this draw was waiting for a new child output. -/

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
open JoinLoop (fieldNat)
open Signer.Scan.RingRows (Run)
open TopSeek (loc field)
open LowerFrames (seekPC count_le count base capacity modulus)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {plan : Plan} {a : Layer} {q : Hash} {s t : MachineState}
  {T : Tree} {f : Tree.Prepare} {j cycles : Nat}

theorem back_to_parent (saved : AllSaved plan a q s T f) (cov : Covered s a)
    (mode : ModeZero a s) (lo : 2 ≤ j) (high : 2*j+1 < count a)
    (free : delivered s a j < capacity a j) (off : cursorAt s j = 0)
    (need : Seen s a j (stepAt s j+1))
    (pc : s.pc = loc (seekPC a) 18)
    (frame : s.getReg .x4 = w (base (requestIndex j (stepAt s j)))) :
    Once a q T f j plan s := by
  obtain ⟨z⟩ := unpack_inner saved lo high
  have := count_le a
  have dx := (saved (2*j) (by omega) (by omega)).state.expose.size
  have py := (saved (2*j+1) (by omega) high).state.expose.size
  rw [z.left] at dx
  rw [z.right] at py
  have child := (saved (requestIndex j (stepAt s j)) (by unfold requestIndex;omega)
    (by unfold requestIndex;omega)).state.expose.parent
  rw [show requestIndex j (stepAt s j)/2 = j by unfold requestIndex;omega] at child
  have st := z.parked.cursor
  unfold cursorAt at off
  rw [off,← z.idx.cap] at st
  obtain ⟨t,path,keep,reg,row⟩ := lazy_return (a := stepAt s j) (LowerFrames.site a) pc
    (by omega) frame child z.fixed.kids rfl st (need.1.trans dx) (need.2.trans py)
  exact z.execute saved cov mode free path keep reg row need

#print axioms back_to_parent
end
end Alias29.U2752.JoinSweep

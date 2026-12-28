import Uniform2752JoinPatch

/-! Frame reads for a producer other than the one being updated. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch.Next (Layout)
open TopBatch (read w small Valid)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Metadata)
open Uniform2752.JoinPackets (Producer)
open JoinBand (Band)
open Signer.Scan.Attached (Layer)
open LowerFrames (base count count_le capacity list_span)
open TopSeek (stateAddr)
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 17000

variable {a : Layer} {i j n : Nat} {s t : MachineState} {head x : Word} {p : Producer}

theorem Patch.header (h : Patch a i s t) (hi : i < count a) (hj : j < count a)
    (ne : i ≠ j) : t.getMem (w (base j+32)) = s.getMem (w (base j+32)) := by
  have := count_le a
  have addr : (w (base j+32)).toNat = base j+32 := small (by unfold base;omega)
  exact (h.frames hi hj ne).word (by unfold base;omega) _ (by rw [addr];unfold base;omega)
    (by rw [addr];omega) (by rw [addr];omega)

theorem Patch.fixed (h : Patch a i s t) (hi : i < count a) (hj : j < count a)
    (ne : i ≠ j) (f : Fixed s a j head) : Fixed t a j head := by
  have := count_le a
  have same := h.frames hi hj ne
  refine ⟨?_,?_,?_,?_,(h.label hi (j := j/2) (by omega)).trans f.label,
    (h.header hi hj ne).trans f.header,?_,?_,?_⟩
  all_goals rw [same _ (by omega) (by omega) ⟨by unfold base;omega,by unfold base;omega⟩]
  all_goals
    first
    | exact f.first
    | exact f.limit
    | exact f.kids
    | exact f.parent
    | exact f.out
    | exact f.used
    | exact f.stop

theorem Patch.metadata (h : Patch a i s t) (hi : i < count a) (hj : j < count a)
    (ne : i ≠ j) (f : Metadata s a j n p x) : Metadata t a j n p x := by
  have := count_le a
  have same := h.frames hi hj ne
  refine ⟨?_,?_,?_,?_,?_,(h.label hi (j := j/2) (by omega)).trans f.label,
    by rw [h.header hi hj ne,f.header],?_,?_,h.tree.trans f.tree⟩
  all_goals rw [same _ (by omega) (by omega) ⟨by unfold base;omega,by unfold base;omega⟩]
  all_goals
    first
    | exact f.first
    | exact f.last
    | exact f.limit
    | exact f.kids
    | exact f.parent
    | exact f.ptr
    | exact f.out

#print axioms Patch.fixed
#print axioms Patch.metadata
end Alias29.U2752.JoinSweep

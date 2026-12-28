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

structure FrameCopy (a : Layer) (j : Nat) (s t : MachineState) : Prop where
  bound : j < count a
  same : Band s t (base j) (base j+64)
  label : read t (base (j/2)+12) = read s (base (j/2)+12)
  tree : t.getMem 0x2008 = s.getMem 0x2008

theorem Patch.copy (h : Patch a i s t) (hi : i < count a) (hj : j < count a)
    (ne : i ≠ j) : FrameCopy a j s t :=
  ⟨hj,h.frames hi hj ne,h.label hi (by omega),h.tree⟩

theorem FrameCopy.header (h : FrameCopy a j s t) : t.getMem (w (base j+32)) = s.getMem (w (base j+32)) := by
  have := count_le a
  have := h.bound
  have addr : (w (base j+32)).toNat = base j+32 := small (by unfold base;omega)
  exact h.same.word (by unfold base;omega) _ (by rw [addr];unfold base;omega)
    (by rw [addr];omega) (by rw [addr];omega)

theorem FrameCopy.fixed (h : FrameCopy a j s t) (f : Fixed s a j head) : Fixed t a j head := by
  have := count_le a
  have := h.bound
  have same := h.same
  refine ⟨?_,?_,?_,?_,h.label.trans f.label,
    (h.header).trans f.header,?_,?_,?_⟩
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

theorem FrameCopy.metadata (h : FrameCopy a j s t) (f : Metadata s a j n p x) : Metadata t a j n p x := by
  have := count_le a
  have := h.bound
  have same := h.same
  refine ⟨?_,?_,?_,?_,?_,h.label.trans f.label,
    by rw [h.header,f.header],?_,?_,h.tree.trans f.tree⟩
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

#print axioms FrameCopy.fixed
#print axioms FrameCopy.metadata
end Alias29.U2752.JoinSweep

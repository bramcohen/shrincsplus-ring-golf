import Uniform2752JoinCovered

/-! Memory used by the lazy producers lies in two intervals outside
the offer callback. The restored tree word is a separate obligation. -/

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
open LowerFrames (count_le count base capacity modulus list_span)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

structure Restored (s t : MachineState) : Prop where
  tree : t.getMem 0x2008 = s.getMem 0x2008
  frames : Band s t 0x80000 0xb2010
  slots : Band s t 0xc0000 (2^24)

variable {a : Layer} {q : Hash} {T : Tree} {f : Tree.Prepare} {p : Plan}
  {s t : MachineState} {j : Nat}

theorem Restored.frame (h : Restored s t) (hi : j < count a) : FrameCopy a j s t := by
  have := count_le a
  refine ⟨hi,?_,?_,h.tree⟩
  · intro z lo l valid
    exact h.frames z (by unfold base at lo;omega) (by unfold base at l;omega) valid
  · apply h.frames
    · unfold base;omega
    · unfold base;omega
    · constructor <;> unfold base <;> omega

theorem Restored.saved (h : Restored s t) (init : AllSaved p a q s T f) :
    AllSaved p a q t T f := by
  intro i lo hi
  have low : 0xc0000 ≤ start a i := (list_span hi.le).1
  have extent := room hi
  unfold buffer at extent
  exact ((init i lo hi).copy (h.frame hi)
    (fun z l r v => h.frames z l (by omega) v)
    (fun z l r v => h.slots z (by omega) (by omega) v) p.charge rfl).1

theorem Restored.length (h : Restored s t) (hi : j < count a) :
    delivered t a j = delivered s a j := by
  have := count_le a
  rw [delivered,delivered,(h.frame hi).same (base j+4) (by omega) (by omega)
    ⟨by unfold base;omega,by unfold base;omega⟩]

theorem Restored.cursor (h : Restored s t) (hi : j < count a) :
    stepAt t j = stepAt s j ∧ cursorAt t j = cursorAt s j := by
  have := count_le a
  have same := (h.frame hi).same
  rw [stepAt,stepAt,cursorAt,cursorAt,
    same (base j+24) (by omega) (by omega) ⟨by unfold base;omega,by unfold base;omega⟩,
    same (base j+28) (by omega) (by omega) ⟨by unfold base;omega,by unfold base;omega⟩]
  exact ⟨rfl,rfl⟩

theorem Restored.covered (h : Restored s t) (cov : Covered s a) : Covered t a := by
  intro i lo hi
  have cur := h.cursor (a := a) (j := i) (by omega)
  rw [drawsAt,cur.1,cur.2,Seen,h.length (by omega),h.length hi]
  exact cov i lo hi

#print axioms Restored.saved
#print axioms Restored.covered
end
end Alias29.U2752.JoinSweep

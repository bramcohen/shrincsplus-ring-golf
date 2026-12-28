import Uniform2752JoinReturned

/-! Recover the child frame from the actual internal batch return. -/

namespace Alias29.U2752.JoinNode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small)
open TopBatch.Next (Layout)
open JoinAction (slots Located)
open JoinPick (Resident)
open JoinRecover (Child)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (read_word)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {s t : MachineState} {g : TopBatch.Next.Layout} {p k blocks cycles i : Nat}
  {q : Hash} {b : Word} {ys : TopBatch.Items} {c : Child}

theorem Returned.ofBatch (h : Pre g p k s) (base : read s g.f = g.a)
    (done : OwnerLoop.Batch q b i g p k s t ys blocks cycles)
    (a : c.start = g.a) (r : c.first.length = g.r)
    (count : g.r+blocks = (slots c).length)
    (used : read t (g.f+52) = g.d+4*c.batch.length)
    (ok : Produced t g.d k c) : Returned t g.f g.d k c := by
  have := h.aligned.1
  have := h.parent.1
  have := h.parent.2.2
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  refine ⟨ok,?_,?_,?_,used,by rw [a];exact h.aligned.2,?_⟩
  · rw [a,done.unchanged g.f ⟨by omega,by omega⟩ (.inr (by omega))
      (by omega) (by omega) (by omega) (.inl (by omega)),base]
  · rw [a,r,done.completeEq]
  · rw [done.unchanged (g.f+48) ⟨by omega,by omega⟩ (.inr (by omega))
      (by omega) (by omega) (by omega) (.inl (by omega)),h.out]
  · rw [a,← count]
    have := done.count
    have := h.space
    omega

#print axioms Returned.ofBatch
end
end Alias29.U2752.JoinNode

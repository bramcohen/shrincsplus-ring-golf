import Uniform2752JoinListed

/-! Read the two root rows from the completed suffix. Parent pointers
are enumerated in emitted order even when slots were reused. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (w small read)
open JoinSweep (Cursor Suffix Plan)
open RingRows (Run)
open JoinSweep (buffer)
open Uniform2752.Digest (Place)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {s t : MachineState} {l : Layer} {plan : Plan} {p : Place}

theorem root_grid (cur : Cursor l s 1 t) (all : Suffix l plan.child plan.label 1 t)
    (kids : read s (0x92040+16) = 0x92080)
    (paths : Paths p l t (pointers (plan.child 2)) (pointers (plan.child 3))) :
    Grid p l t := by
  have bound : 3 < LowerFrames.count l := by cases l <;> decide
  have a := all 2 (by decide) (by omega)
  have b := all 3 (by decide) bound
  have lrow := listed a (by omega)
  have rrow := listed b bound
  have lo : left t = w (buffer l 2) := by
    change TopCombine.read t (w (LowerFrames.base 2+48)) = _
    rw [TopBatch.word_read,a.result.out]
  have hi : leftEnd t = w (buffer l 2+4*(pointers (plan.child 2)).length) := by
    change TopCombine.read t (w (LowerFrames.base 2+52)) = _
    rw [TopBatch.word_read,a.result.used,pointers_size]
  have start : right t = w (buffer l 3) := by
    change TopCombine.read t (w (LowerFrames.base 3+48)) = _
    rw [TopBatch.word_read,b.result.out]
  have stop : rightEnd t = w (buffer l 3+4*(pointers (plan.child 3)).length) := by
    change TopCombine.read t (w (LowerFrames.base 3+52)) = _
    rw [TopBatch.word_read,b.result.used,pointers_size]
  refine ⟨returned_kids cur kids,?_,?_,?_,?_,?_⟩
  · rw [lo,hi];exact lrow.range
  · rw [start,stop];exact rrow.range
  · rw [lo,hi]
    intro z hz
    obtain ⟨ptr,mem,eq⟩ := lrow.ptr hz
    rw [eq];exact lrow.entry _ mem
  · rw [start,stop]
    intro z hz
    obtain ⟨ptr,mem,eq⟩ := rrow.ptr hz
    rw [eq];exact rrow.entry _ mem
  · rw [lo,hi,start,stop]
    intro z y hz hy
    obtain ⟨a',ha,ea⟩ := lrow.ptr hz
    obtain ⟨b',hb,eb⟩ := rrow.ptr hy
    rw [ea,eb]
    exact paths a' ha b' hb

#print axioms root_grid
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch

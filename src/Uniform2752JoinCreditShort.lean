import Uniform2752JoinNormalizedStop
import Uniform2752JoinHandoffCredit

/-! A batch exhaustion with fewer new matches than the credit left
at handoff forces a shortage in the logical root recovery list. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer (Tree)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.Digest (Place)
open TopBatch (w read)
open JoinSweep (Plan Travel ModeZero AllSaved Covered RootData Offers AtSeek Issued cost)
open LowerFrames (seekPC base)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {s t u : MachineState} {l : Layer} {plan r : Plan} {out : List Pair}
  {q : Hash} {T : Tree} {f : Tree.Prepare} {n : Nat}
open JoinSweep (CleanHeap stepAt prior remainingPairs rootTest)
open Uniform2752.JoinRows (layout)

theorem Handoff.short (h : CleanHeap l q T f)
    (back : Handoff l q T f h.plan r s t n (LowerFrames.offers l).toNat)
    (short : (remainingPairs r l (stepAt t 1)).length < slots t) :
    ((Uniform2752.JoinClean.scan T f).run (JoinWrite.table q) 1 (Uniform2752.JoinRows.layout T.layer)).batch.length <
      (Uniform2752.JoinRows.layout T.layer).out := by
  have total : (prior r l (stepAt t 1)).length + (remainingPairs r l (stepAt t 1)).length <
      (LowerFrames.offers l).toNat := by
    rw [← back.spent]
    exact Nat.add_lt_add_left short _
  rw [prior,remainingPairs,rootTest,back.child] at total
  have bad := h.stopped (stepAt t 1) total
  exact (Uniform2752.JoinRun.failure T f (JoinWrite.table q) 1 (Uniform2752.JoinRows.layout T.layer) bad).resolve_left
    (fun neg => neg h.clean)

#print axioms Handoff.short
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall

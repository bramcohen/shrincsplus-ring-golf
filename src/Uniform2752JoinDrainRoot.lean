import Uniform2752JoinDrainBook

/-! Complete the children from the suspended heap while preserving the first pass STEP count. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores.UpperOffer (Entry Pair regs Snapshot)
open LowerFrames (seekPC)
open TopSeek (loc Span)
open LowerSeek (matchedIndex)
open TopCombine (Kept Valid Row Outer leftMore rightMore pointed)
open TopBatch (w read small)
open RingRows (Run)
open JoinSweep (Plan vector normalized rootTest remainingPairs stepAt)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {d s t u : MachineState} {l : Layer} {p : Place} {h : Hash} {a : Plan}
  {x y m i j : Nat} {xs ys : List Nat}

open Uniform2752.JoinProducer (Tree)
open JoinSweep (CleanHeap CanFinish)
variable {T : Tree} {f : Tree.Prepare} {r : Plan} {n credit : Nat}

theorem to_grid (clean : CleanHeap l h T f)
    (back : Handoff l h T f clean.plan r s t n credit) (p : Place) :
    ∃ d, Run h t d (JoinSweep.cost r.charge (LowerFrames.count l-2)) ∧
      Transfer t d ∧ Started l d d ∧ Grid p l d ∧ Book l r d ∧ stepAt d 1 = stepAt t 1 := by
  obtain ⟨v,steps,res⟩ := OwnerBatch.full (.lower (LowerFrames.site l)) back.pc
    back.mode.mode back.mode.clean
  have localRun : ∀ j, 2 ≤ j → j < LowerFrames.count l → CanFinish r l h v j :=
    fun j lo hi => restart_node res ((back.saved j lo hi).state.run clean.layerEq lo hi)
  obtain ⟨d,path,tr,started,cur,all,edges⟩ := at_root localRun res.pc
    (res.frame.trans back.mode.last) res.mode ((res.regs _ (by decide)).trans back.mode.root)
    (restart_ports res back.mode.ports) ((res.regs _ (by decide)).trans back.ctrl)
  have init : Run h t v 0 := .steps steps
  have cr := restart_cursor res cur
  refine ⟨d,by simpa only [Nat.zero_add] using init.trans path,
    Batch.chain (restart_transfer res) tr,started,
    root_grid (plan := r) cr all back.data.kids (root_paths p all edges),⟨?_,?_⟩,?_⟩
  · have e := all 2 (by decide) (by cases l <;> decide)
    rw [back.label,clean.label] at e
    exact e
  · have e := all 3 (by decide) (by cases l <;> decide)
    rw [back.label,clean.label] at e
    exact e
  · exact cr.frames _ (by decide) (by decide) ⟨by decide,by decide⟩

#print axioms to_grid

end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery

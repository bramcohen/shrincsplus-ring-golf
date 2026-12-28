import Uniform2752JoinDrainWalk
import Uniform2752JoinDrainRoot

/-! A completed child scan either terminates on an offer or exhausts too few fresh pairs to fill the logical root. -/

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
open JoinSweep (CleanHeap)
variable {T : Tree} {f : Tree.Prepare} {r : Plan} {n : Nat}

def Shortage (T : Tree) (f : Tree.Prepare) (h : Hash) :=
  ((Uniform2752.JoinClean.scan T f).run (JoinWrite.table h) 1
    (Uniform2752.JoinRows.layout T.layer)).batch.length <
      (Uniform2752.JoinRows.layout T.layer).out

/-- The prefix ends at the actual machine stop. The terminal callback
or miss return is a separate suffix. Only the 55 branch exhausts rows. -/
def Drained (p : Place) (l : Layer) (h : Hash) (T : Tree) (f : Tree.Prepare)
    (r : Plan) (t u : MachineState) (paid : Nat) :=
  ∃ v i j, Run h t v (JoinSweep.cost r.charge (LowerFrames.count l-2)+i) ∧
    Environment l v ∧ Stop p l v ∧ 0 < slots v ∧ slots v + i = slots t ∧
    Run h v u j ∧ End p l v u ∧ j ≤ slots v ∧ paid = i+j ∧
    ((v.pc = (parent l).base ∧ i < (remainingPairs r l (stepAt t 1)).length) ∨
     (v.pc = (parent l).pc 55 ∧ i = (remainingPairs r l (stepAt t 1)).length ∧
       (remainingPairs r l (stepAt t 1)).length < slots t ∧ Shortage T f h))

theorem drain (clean : CleanHeap l h T f)
    (back : Handoff l h T f clean.plan r s t n (LowerFrames.offers l).toNat)
    (positive : 0 < slots t) (p : Place) :
    ∃ u k, Run h t u (JoinSweep.cost r.charge (LowerFrames.count l-2)+k) ∧
      k ≤ slots t ∧ End p l t u ∧ Drained p l h T f r t u k := by
  obtain ⟨d,prepare,tr,started,g,v,step⟩ := to_grid clean back p
  have result := scan_all (h := h) g v started (tr.env back.env)
    (by rw [tr.slots_eq];exact positive)
  rw [step] at result
  obtain ⟨z,i,u,j,first,stop,kind,run,le,done⟩ := result
  have count := first.debit.trans tr.slots_eq
  have pos := first.positive
  refine ⟨u,i+j,prepare.trans (first.run.trans run),by omega,
    done.pre (tr.frame.trans first.frame),z,i,j,prepare.trans first.run,
    first.env,stop,pos,count,run,done,le,rfl,?_⟩
  rcases kind with callback | ⟨pc,eq⟩
  · exact .inl callback
  have short : (remainingPairs r l (stepAt t 1)).length < slots t := by omega
  exact .inr ⟨pc,eq,short,Handoff.short clean back short⟩

#print axioms drain

end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery

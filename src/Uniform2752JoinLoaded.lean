import Uniform2752JoinAgain
import Uniform2752JoinNextOffer
import Uniform2752JoinCleanPass

/-! The caller, root cursor and child snapshots at a lazy offer.
On retry, the next search starts at the saved partner suffix. -/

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

structure JoinLoaded (plan : Plan) (l : Layer) (q : Hash) (s : MachineState)
    (T : Tree) (f : Tree.Prepare) (out : List Pair) : Prop where
  saved : AllSaved plan l q s T f
  cov : Covered s l
  mode : ModeZero l s
  ctrl : s.getReg .x3 = 0xb2000
  pos : s.getMem 0xb2008 = s.getMem 0x2008
  data : RootData plan l s
  prefixOk : Offers plan l s out

theorem JoinLoaded.preserve (z : JoinLoaded plan l q s T f out) (run : Travel l q T f 1 plan r s t n) :
    Transfer s t ∧ t.getReg .x3 = 0xb2000 ∧ t.getMem 0xb2008 = t.getMem 0x2008 := by
  obtain ⟨tr,eq⟩ := Batch.retained_transfer run.run run.memory (run.regs _ (by decide))
  exact ⟨tr,(run.regs _ (by decide)).trans z.ctrl,eq.trans (z.pos.trans run.tree.symm)⟩

theorem JoinLoaded.retry (z : JoinLoaded plan l q s T f out) (again : Again q l s t)
    (root : s.getReg .x4 = s.getReg .x6) :
    JoinLoaded plan l q t T f out ∧ AtSeek t l 1 := by
  obtain ⟨restore,pos⟩ := again.restored z.pos
  obtain ⟨mode,pc⟩ := again.lazy_regs z.mode root
  have hi : 1 < LowerFrames.count l := by cases l <;> decide
  obtain ⟨step,cur⟩ := restore.cursor hi
  refine ⟨⟨restore.saved z.saved,restore.covered z.cov,mode,again.next.ctrl,pos,
    ⟨?_,z.data.left,z.data.right⟩,?_⟩,pc⟩
  · exact (restore.frames _ (by decide) (by decide) (by constructor <;> decide)).trans z.data.kids
  · rw [Offers,step,cur];exact z.prefixOk

#print axioms JoinLoaded.preserve
#print axioms JoinLoaded.retry
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall

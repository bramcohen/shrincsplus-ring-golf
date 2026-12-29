import Uniform2752JoinBatchComplete
import Uniform2752JoinBatchStart
import Uniform2752JoinReservePiece
import Uniform2752JoinRowRoot
import Uniform2752JoinVisit

/-! The installed lower call meets the visit price for every hash.
A clean heap is charged for the logical walk. The fallback is
covered by the physical producer allowance, even after a twin. -/

namespace Alias29.U2752.JoinSweep.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000


variable {l : Layer} {s t : MachineState} {j i n : Nat}

open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Focus AnyAdded)
open JoinPick (changes)

open Signer.Scan.Attached.Route.LowerCall.Physical (Graph Point bump)
open Signer.Scan.Attached.Route.LowerCall.Tip (blocks)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Same step_any)
open LowerFrames (seekPC)
open Signer.Scan.RingRows (Run)
open TopSeek (loc)

open Signer.Scan.Attached.Route.LowerCall (Again)
open JoinBand (Band)
open JoinLoop (Updated fieldNat)
variable {q : Hash} {u : MachineState} {m a p : Nat}

open Signer.Scan.Attached.Route.LowerCall.Batch (Listed Grid)
open Uniform2752.Digest (Place)
variable {init : MachineState} {xs ys : List Nat}

theorem finalize (q : Hash) (l : Layer) : Finalize q l := by
  intro i init s nx ny h pc
  obtain ⟨g,idx,prior,src,input⟩ := h.input
  obtain ⟨t,ps,n,k,path,done,chain⟩ :=
    OwnerLoop.linked_full q (.lower (LowerFrames.site l)) pc input h.lo h.kids idx prior h.graph src
  have run : Run q s t n := path.replay (R := Run q) Run.steps Run.hash Run.trans
  have size := done.count.trans_eq idx.cap
  have := h.row.size
  exact ⟨t,n,run,by omega,batch_result h idx prior input done chain⟩

end
end Alias29.U2752.JoinSweep.Physical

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
open JoinSweep (cursorAt stepAt prior)

open JoinSweep (CleanHeap LeafInputs producerLimit)
variable {A : Word → Prop} {old decoded : MachineState} {p : Place}
  {b leafPrice : Nat}


open scoped Classical


variable {a : BitVec 256} {R : Recipe}

theorem physical_recovery (q : Hash) (p : Place) (l : Layer) :
    PhysicalRecovery q p l (JoinSweep.Physical.Live l) :=
  JoinSweep.Physical.recovery_of_finalize (JoinSweep.Physical.finalize q l) p

theorem lazy_piece (req : Request A old decoded p n b l s)
    (ok : ∀ x, A x → Safe x) (covers : ∀ x, CountCell x → A x)
    (tab : allCounts (Bitmap.mem old))
    (leaves : Leaves q l s (fun v => LeafInputs l q v (R q p a l).1 (R q p a l).2) leafPrice) :
    PaidSign.Piece image q (fun t => Report A p l s t ∧ Preserved s t) s
      (visitPrice R leafPrice l q p a) := by
  by_cases clean : CleanHeap l q (R q p a l).1 (R q p a l).2
  · exact clean_visit_piece req ok covers tab leaves clean
  rw [visitPrice_dirty clean,flatFee,← Nat.add_assoc]
  exact (physical_seek q p l).piece (physical_recovery q p l)
    (fun _ _ _ ready => JoinSweep.Physical.Live.initial ready) req ok covers tab leaves

#print axioms physical_recovery
#print axioms lazy_piece
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall

import Uniform2752JoinAllowance

/-! Paid lower-tree call from the real prologue. The leaf routine
supplies the tree word and triples. All producer, search and callback
work after its return is charged here. -/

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
open JoinSweep (CleanHeap LeafInputs producerLimit)
variable {A : Word → Prop} {old decoded : MachineState} {p : Place}
  {b leafPrice budget : Nat}

theorem clean_run (req : Request A old decoded p n b l s)
    (ok : ∀ x, A x → Safe x) (tab : allCounts (Bitmap.mem s))
    (leaves : Leaves q l s (fun v => LeafInputs l q v T f) leafPrice)
    (clean : CleanHeap l q T f) :
    ∃ t k, Run q s t k ∧ k ≤ leafPrice + producerLimit l + (LowerFrames.offers l).toNat ∧
      Report A p l s t ∧ Preserved s t := by
  obtain ⟨a,go,enter⟩ := LowerFrames.entry req.pc
  rw [req.link] at enter
  obtain ⟨v,k,path,price,out,data⟩ := leaves a enter
  have keep := (prologue enter).trans out.frame
  have env : Environment l v :=
    ⟨out.base.trans ((enter.kept .x2 (by decide)).trans req.base),out.link.trans enter.saved,
      keep.counts tab⟩
  obtain ⟨t,m,rest,limit,done⟩ := (clean.setup data).run out.pc env p
  have bound := clean.cost_le
  have first : Run q s a 0 := .steps go
  have combined := done.pre keep
  exact ⟨t,_,first.trans (path.trans rest),by omega,combined.report ok,combined.frame⟩

theorem clean_piece (req : Request A old decoded p n b l s)
    (ok : ∀ x, A x → Safe x) (covers : ∀ x, CountCell x → A x)
    (tab : allCounts (Bitmap.mem old))
    (leaves : Leaves q l s (fun v => LeafInputs l q v T f) leafPrice)
    (clean : CleanHeap l q T f)
    (fits : leafPrice + producerLimit l + (LowerFrames.offers l).toNat ≤ budget) :
    PaidSign.Piece image q (Report A p l s) s budget := by
  have counts := allCounts.preserve (t := s) tab (fun x hx => req.extra x (covers x hx))
  obtain ⟨t,k,w,le,report,_⟩ := clean_run req ok counts leaves clean
  obtain ⟨o,path⟩ := w.piece (post := Report A p l s) report
  exact ⟨o,path.weaken (le.trans fits) le_rfl⟩

#print axioms clean_run
#print axioms clean_piece
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall

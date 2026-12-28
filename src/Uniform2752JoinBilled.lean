import Uniform2752JoinMetered

/-! A paid lower-tree call with a witnessed price.
Lazy delivery charges precisely the requested callback prefix and
weighted producer outputs. Recovery retains the flat upper bound. -/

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

def Billed (clean : CleanHeap l q T f) (p : Place) (v : MachineState) (n : Nat) :=
  ∃ start, LowerFrames.Ready l v start ∧
    ((∃ t, LastOffer l q T f clean.plan start t n p) ∨
      (n = producerLimit l + (LowerFrames.offers l).toNat ∧
        ∃ r t k, Handoff l q T f clean.plan r start t k (slots start) ∧ 0 < slots t ∧
          ∃ a u xs i m, Meter l q T f clean.plan start a u xs i ∧
            Travel l q T f 1 a r u t m ∧ k = i + m ∧ xs = prior r l (stepAt t 1)))

theorem Billed.flat {clean : CleanHeap l q T f} (z : Billed clean p s n) :
    n ≤ producerLimit l + (LowerFrames.offers l).toNat := by
  obtain ⟨start,ready,⟨t,last⟩ | ⟨flat,_⟩⟩ := z
  · obtain ⟨a,v,ys,i,r,u,y,m,prev,_,_,_,_,_,price⟩ := last.exactPrice
    have count := initialized ready
    have credit := prev.credit
    have live := prev.live
    have limit := clean.cost_le
    unfold remaining at price
    omega
  · exact flat.le

theorem charged_run (clean : CleanHeap l q T f) (data : LeafInputs l q s T f)
    (pc : s.pc = LowerFrames.resumePC l) (env : Environment l s) (p : Place) :
    ∃ t k n, Run q s t k ∧ k ≤ n ∧ End p l s t ∧ Billed clean p s n := by
  obtain ⟨start,t,k,ready,path,⟨last,done⟩ | ⟨r,handoff,live,trace⟩⟩ :=
    (clean.setup data).metered pc env p
  · exact ⟨t,k,k,path,le_rfl,done,start,ready,.inl ⟨t,last⟩⟩
  · have mode := handoff.mode
    obtain ⟨u,j,rest,limit,done⟩ := Batch.clean_pass (plan := r) (q := q) (f := f)
      clean.layerEq (fun i lo hi => (handoff.saved i lo hi).state) handoff.pc mode.mode
      mode.clean mode.last mode.root mode.ports handoff.ctrl handoff.data.kids handoff.env p
    have price := handoff.price
    have count := initialized ready
    have bound := clean.cost_le
    exact ⟨u,_,producerLimit l + (LowerFrames.offers l).toNat,path.trans rest,by omega,
      done.pre ((prepared ready).trans handoff.frame),
      start,ready,.inr ⟨rfl,r,t,k,handoff,live,trace⟩⟩

theorem billed_piece (req : Request A old decoded p n b l s)
    (ok : ∀ x, A x → Safe x) (covers : ∀ x, CountCell x → A x)
    (tab : allCounts (Bitmap.mem old))
    (leaves : Leaves q l s (fun v => LeafInputs l q v T f) leafPrice)
    (clean : CleanHeap l q T f) :
    ∃ v fee, LeafInputs l q v T f ∧ Billed clean p v fee ∧
      PaidSign.Piece image q (fun t => Report A p l s t ∧ Preserved s t) s (leafPrice + fee) := by
  have counts := allCounts.preserve (t := s) tab (fun x hx => req.extra x (covers x hx))
  obtain ⟨a,go,enter⟩ := LowerFrames.entry req.pc
  rw [req.link] at enter
  obtain ⟨v,k,path,price,out,data⟩ := leaves a enter
  have keep := (prologue enter).trans out.frame
  have env : Environment l v :=
    ⟨out.base.trans ((enter.kept .x2 (by decide)).trans req.base),out.link.trans enter.saved,
      keep.counts counts⟩
  obtain ⟨t,m,fee,rest,limit,done,bill⟩ := charged_run clean data out.pc env p
  have first : Run q s a 0 := .steps go
  have combined := done.pre keep
  obtain ⟨o,w⟩ := (first.trans (path.trans rest)).piece
    (post := fun t => Report A p l s t ∧ Preserved s t) ⟨combined.report ok,combined.frame⟩
  exact ⟨v,fee,data,bill,o,w.weaken (by omega) le_rfl⟩

#print axioms Billed.flat
#print axioms billed_piece
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall

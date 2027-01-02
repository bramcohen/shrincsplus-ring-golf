import Uniform2752JoinLoaded

/-! A root match takes the actual branch to the offer callback.
The other exit is the instruction that starts recovery. -/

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

theorem JoinLoaded.seek_offer (z : JoinLoaded plan l q s T f out) (pc : AtSeek s l 1)
    (hl : T.layer = Tip.JoinTip.layer l) (p : Place) :
    ∃ r t n, Travel l q T f 1 plan r s t n ∧ Transfer s t ∧
      ((t.pc = Batch.fullPC l ∧ t.getReg .x3 = 0xb2000 ∧ RootData r l t ∧
        JoinSweep.cursorAt t 1 = 0 ∧ Offers r l t out) ∨
       (Stop p l t ∧ t.pc = (parent l).base ∧ t.getReg .x4 = t.getReg .x6 ∧ ∃ x, JoinLoaded r l q t T f (out ++ [x]))) := by
  have children : JoinSweep.Deeper l q T f 1 :=
    fun _ lo hi => JoinSweep.requests hl lo hi
  obtain ⟨r,t,n,path,⟨full,data,zero,prior⟩ | ⟨data,here,frame,left,right,x,st⟩⟩ :=
    z.data.next z.saved z.cov z.mode z.prefixOk pc children
  · obtain ⟨tr,ctrl,_⟩ := z.preserve path
    refine ⟨r,t,n,path,tr,.inl ⟨?_,ctrl,data,zero,prior⟩⟩
    unfold JoinSweep.AtFull at full
    rw [full,Batch.fullPC,LowerSeek.fullIndex,LowerSeek.matchedIndex]
    split <;> rfl
  · have mode := path.mode z.mode
    have eq : t.getReg .x4 = t.getReg .x6 := by rw [frame,mode.root];rfl
    have branch := OwnerMatched.root (.lower (LowerFrames.site l)) here eq
    rw [batch_offer] at branch
    let u := t.setPC (parent l).base
    have jump : Travel l q T f 1 r r t u 0 :=
      Travel.quiet path.saved path.covered branch ⟨fun _ _ => rfl,rfl⟩
    have run := path.trans jump
    obtain ⟨tr,ctrl,pos⟩ := z.preserve run
    have atOffer : Stop p l u := lazy_stop p run.saved run.covered ctrl rfl left right
    refine ⟨r,u,_,run,tr,.inr ⟨atOffer,rfl,eq,x,run.saved,run.covered,run.mode z.mode,
      ctrl,pos,⟨?_,data.left,data.right⟩,?_⟩⟩
    · exact data.kids
    · exact st

theorem JoinLoaded.seek (z : JoinLoaded plan l q s T f out) (pc : AtSeek s l 1)
    (hl : T.layer = Tip.JoinTip.layer l) (p : Place) :
    ∃ r t n, Travel l q T f 1 plan r s t n ∧ Transfer s t ∧
      ((t.pc = Batch.fullPC l ∧ t.getReg .x3 = 0xb2000 ∧ RootData r l t ∧
        JoinSweep.cursorAt t 1 = 0 ∧ Offers r l t out) ∨
       (Stop p l t ∧ t.getReg .x4 = t.getReg .x6 ∧ ∃ x, JoinLoaded r l q t T f (out ++ [x]))) := by
  obtain ⟨r,t,n,path,tr,exit⟩ := z.seek_offer pc hl p
  exact ⟨r,t,n,path,tr,exit.imp_right fun h => ⟨h.1,h.2.2⟩⟩

#print axioms JoinLoaded.seek_offer
#print axioms JoinLoaded.seek
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall

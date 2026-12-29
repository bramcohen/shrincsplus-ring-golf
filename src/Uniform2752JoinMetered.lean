import Uniform2752JoinMeter
import Uniform2752JoinEmitted

/-! Separate the exact lazy bill from the flat recovery bill.
The same physical execution carries both the price and the return frame. -/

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


open JoinSweep (CleanHeap emitted)
variable {p : Place} {start : MachineState}

def work (l : Layer) (s : MachineState) :=
  JoinSweep.cost (emitted l s) (LowerFrames.count l-2)

theorem LastOffer.bill {clean : CleanHeap l q T f}
    (last : LastOffer l q T f clean.plan start t n p) :
    ∃ plan s xs i r u x m,
      Meter l q T f clean.plan start plan s xs i ∧ Travel l q T f 1 plan r s u m ∧
      JoinLoaded r l q u T f (xs ++ [x]) ∧ u.pc = (parent l).base ∧ Run q u t 1 ∧
      n = xs.length + 1 + work l u ∧ xs.length + 1 ≤ slots start := by
  obtain ⟨a,v,ys,i,b,w,y,m,prev,path,offer,pc,used,_,price⟩ := last.exactPrice
  have sum := clean.emitted_total (path.child.trans prev.child) path.saved
  have live := prev.live
  have credit := prev.credit
  unfold remaining at price
  refine ⟨a,v,ys,i,b,w,y,m,prev,path,offer,pc,used,?_,by omega⟩
  unfold work
  omega

theorem Setup.metered (z : Setup plan l q s T f) (pc : s.pc = LowerFrames.resumePC l)
    (env : Environment l s) (p : Place) :
    ∃ start t n, LowerFrames.Ready l s start ∧ Run q s t n ∧
      ((LastOffer l q T f plan start t n p ∧ End p l s t) ∨
       (∃ r, Handoff l q T f plan r start t n (slots start) ∧ 0 < slots t ∧
         ∃ a v xs i m, Meter l q T f plan start a v xs i ∧
           Travel l q T f 1 a r v t m ∧ n = i + m ∧ xs = prior r l (stepAt t 1))) := by
  obtain ⟨a,ports,port⟩ := LowerFrames.ports_run pc
  obtain ⟨b,k,c,frames,_,_,exit⟩ := LowerFrames.run port.pc
  have ready := LowerFrames.prepare port exit
  have loaded := loaded_at_root ready (z.saved b ready) z.left z.right
  have keep := prepared ready
  have link : b.getMem 0xb2000 = s.getMem 0xb2000 := by
    apply ready.mem _ (by decide) (by decide)
    right
    change base (LowerFrames.length l+1) ≤ 0xb2000
    rw [LowerFrames.length_eq]
    have := LowerFrames.count_le l
    unfold base
    omega
  have state : Environment l b :=
    ⟨ready.state.trans env.state,link.trans env.link,keep.counts env.tab⟩
  have first : Run q s b 0 := .steps (ports.trans frames)
  have live : 0 < slots b := by rw [initialized ready];cases l <;> decide
  have init : Meter l q T f plan b plan b [] 0 :=
    ⟨.nil,.steps (Steps.refl _),fun _ _ => rfl,rfl,rfl,live,by simp,by simp⟩
  obtain ⟨t,n,path,last⟩ := init.finish loaded ⟨exit.pc,exit.root⟩ z.layer state p
  have full := first.trans path
  rw [Nat.zero_add] at full
  exact ⟨b,t,n,ready,full,last.imp_left fun h => ⟨h,h.done.pre keep⟩⟩

#print axioms LastOffer.bill
#print axioms Setup.metered
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall

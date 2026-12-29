import SignRouteTipParentState

/-! Charge the first parent before handing the search back at its
grandparent. A declined offer keeps its previous resume invariant. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (addr cut lists seekPC)
open TopSeek (word first field loc)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {r u s t z v y x m w f : MachineState} {h : Hash}
open Uniform2752.Digest (Place)

variable {p : Place} {A : Word → Prop} {old decoded : MachineState} {n b : Nat}
  {L : MachineState → Prop} {I : MachineState → Nat → Prop} {price leafPrice : Nat}

theorem loaded_parent (h : Hash) (req : Request A old decoded p n b l r)
    (tab : allCounts (Bitmap.mem r)) :
    ∃ u s t z v y x m w f k, Run h r s k ∧ k ≤ LowerLeaf.All.blocks l ∧
      Run h s f (blocks l + blocks l + 1) ∧ Loaded l h r u ∧
      TwoTips h l r u s t z v y ∧ PairEntry h l u y x m ∧ Returned h l r u m w f := by
  obtain ⟨u,s,t,z,v,y,x,m,k,first,bound,path,loaded,d,a⟩ := loaded_pair h req tab
  obtain ⟨w,f,run,out⟩ := a.returned d
  exact ⟨u,s,t,z,v,y,x,m,w,f,k,first,bound,path.trans run.ring,loaded,d,a,out⟩

def AfterParentSeek (h : Hash) (l : Layer) (r : MachineState) (L : MachineState → Prop)
    (price : Nat) (I : MachineState → Nat → Prop) (f : MachineState) (k : Nat) :=
  (k = price ∧ ∃ u s t z v y x m w, L u ∧ TwoTips h l r u s t z v y ∧
    PairEntry h l u y x m ∧ Returned h l r u m w f) ∨ I f k

theorem include_parent_seek (later : Search h p l (AfterParentSeek h l r L price I)) :
    Search h p l (AtPair h l r L (1 + price) (AfterParentSeek h l r L price I)) := by
  intro m budget entry env
  rcases entry with ⟨rfl,u,s,t,z,v,y,x,loaded,d,a⟩|resume
  · obtain ⟨w,f,run,out⟩ := a.returned d
    have after : AfterParentSeek h l r L price I f price :=
      .inl ⟨rfl,u,s,t,z,v,y,x,m,w,loaded,d,a,out⟩
    have tr := out.transfer a d
    obtain ⟨q,k,left,path,lim,g,stop,more⟩ := later f price after (tr.env env)
    exact ⟨q,1+k,left,run.ring.trans path,by omega,
      ⟨g.base.trans tr.base,g.saved.trans tr.saved,g.count.trans tr.count,tr.frame.trans g.frame⟩,
      stop,fun j again => .inr (more j again)⟩
  · obtain ⟨q,k,left,path,lim,g,stop,more⟩ := later m budget resume env
    exact ⟨q,k,left,path,lim,g,stop,fun j again => .inr (more j again)⟩

theorem piece_parent {budget : Nat} (req : Request A old decoded p n b l r)
    (ok : ∀ q, A q → Safe q) (covers : ∀ q, CountCell q → A q)
    (tab : allCounts (Bitmap.mem old)) (leaves : Leaves h l r L leafPrice)
    (later : Search h p l (AfterParentSeek h l r L price I))
    (fits : leafPrice + blocks l + blocks l + 1 + price + (LowerFrames.offers l).toNat ≤ budget) :
    PaidSign.Piece image h (Report A p l r) r budget :=
  piece_pair req ok covers tab leaves (include_parent_seek later) (by omega)

#print axioms loaded_parent
#print axioms include_parent_seek
#print axioms piece_parent
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip

namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Mark Place)
open Attached (Layer)
open Attached.Route (Request)
open Attached.Route.LowerCall (Search)
open Attached.Route.LowerCall.Tip (AfterParentSeek blocks include_parent_seek)
set_option autoImplicit false

theorem Searches.of_parent {h : Hash} {entry tree old : MachineState} {mark : Mark}
    {p : Place} {n b : Nat} {seek : Layer → Nat}
    (later : ∀ {d l s}, Request region old d p n b l s → Data entry tree s mark →
      ∃ I, Search h p l (AfterParentSeek h l s (Attached.Route.LowerCall.Loaded l h s) (seek l) I)) :
    Searches h entry tree old mark p n b (fun l => blocks l + (1 + seek l)) := by
  apply Searches.of_pair
  intro d l s req data
  obtain ⟨I,search⟩ := later req data
  exact ⟨_,include_parent_seek search⟩

theorem parent_price (seek : Layer → Nat) :
    lowerPrice (fun l => blocks l + (1 + seek l)) =
      5375278 + seek .ht2 + seek .ht1 + seek .ht0 := by
  rw [two_tip_price (fun l => 1 + seek l)]
  omega

#print axioms Searches.of_parent
#print axioms parent_price
end Alias29.U2752.Signer.Scan.VisitData

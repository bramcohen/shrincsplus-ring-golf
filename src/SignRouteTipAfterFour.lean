import SignRouteTipFour

/-! Charge the fourth reduction on the initial lower search. The
later search still handles right insertion and all resumed offers. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (FreshTip cut addr lists seekPC leafIndex)
open TopSeek (word Kept AfterZero)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {l : Layer} {j i : Nat} {r u s t z v y x m w f g b c d e q : MachineState}
  {h : Hash} {a : BitVec 256}
open Uniform2752.Digest (Place)
variable {p : Place} {A : Word → Prop} {old decoded : MachineState} {n tries : Nat}
  {L : MachineState → Prop} {I : MachineState → Nat → Prop} {price leafPrice : Nat}

def AfterFour (h : Hash) (l : Layer) (r : MachineState) (L : MachineState → Prop)
    (price : Nat) (I : MachineState → Nat → Prop) (q : MachineState) (k : Nat) :=
  (k = price ∧ ∃ u s b c d e, L u ∧ FourTips h l r u s b c d e q) ∨ I q k

theorem include_four (later : Search h p l (AfterFour h l r L price I)) :
    Search h p l (AfterThird h l r L (blocks l + price) (AfterFour h l r L price I)) := by
  intro b budget entry env
  rcases entry with ⟨rfl,f,g,prior,keep,reduced⟩|resume
  · obtain ⟨u,s,t,z,v,y,x,m,w,loaded,tips,atPair,out⟩ := prior
    have third := reduced.third keep out atPair tips
    obtain ⟨c,d,e,q,_,step,_,run,four⟩ := third.fourth out atPair tips
    have start : AfterFour h l r L price I q price := .inl ⟨rfl,u,s,b,c,d,e,loaded,four⟩
    have tr := four.draw.transfer
    obtain ⟨a,k,left,path,lim,z,stop,more⟩ := later q price start (tr.env env)
    exact ⟨a,0+(blocks l+k),left,Run.trans (.steps step) (run.trans path),by omega,
      ⟨z.base.trans tr.base,z.saved.trans tr.saved,z.count.trans tr.count,tr.frame.trans z.frame⟩,
      stop,fun t again => .inr (more t again)⟩
  · obtain ⟨q,k,left,path,lim,z,stop,more⟩ := later b budget resume env
    exact ⟨q,k,left,path,lim,z,stop,fun t again => .inr (more t again)⟩

theorem piece_four {budget : Nat} (req : Request A old decoded p n tries l r)
    (ok : ∀ q, A q → Safe q) (covers : ∀ q, CountCell q → A q)
    (tab : allCounts (Bitmap.mem old)) (leaves : Leaves h l r L leafPrice)
    (later : Search h p l (AfterFour h l r L price I))
    (fits : leafPrice + 4*blocks l + 1 + price + (LowerFrames.offers l).toNat ≤ budget) :
    PaidSign.Piece image h (Report A p l r) r budget :=
  piece_parent req ok covers tab leaves
    (include_third (include_three (include_four later))) (by omega)

#print axioms include_four
#print axioms piece_four
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip

namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Mark Place)
open Attached (Layer)
open Attached.Route (Request)
open Attached.Route.LowerCall (Search)
open Attached.Route.LowerCall.Tip (AfterFour blocks include_four)
set_option autoImplicit false

theorem Searches.of_four {h : Hash} {entry tree old : MachineState} {mark : Mark}
    {p : Place} {n b : Nat} {seek : Layer → Nat}
    (later : ∀ {d l s}, Request region old d p n b l s → Data entry tree s mark →
      ∃ I, Search h p l (AfterFour h l s (Attached.Route.LowerCall.Loaded l h s) (seek l) I)) :
    Searches h entry tree old mark p n b (fun l => 3*blocks l + 1 + seek l) := by
  have eq : (fun l => 3*blocks l + 1 + seek l) =
      (fun l => blocks l + (1 + (blocks l + (blocks l + seek l)))) := by
    funext l
    omega
  rw [eq]
  apply Searches.of_three
  intro d l s req data
  obtain ⟨I,search⟩ := later req data
  exact ⟨_,include_four search⟩

theorem four_tip_price (seek : Layer → Nat) :
    lowerPrice (fun l => 3*blocks l + 1 + seek l) =
      5375288 + seek .ht2 + seek .ht1 + seek .ht0 := by
  simp only [lowerPrice,blocks,LowerFrames.choose]
  omega

#print axioms Searches.of_four
#print axioms four_tip_price
end Alias29.U2752.Signer.Scan.VisitData

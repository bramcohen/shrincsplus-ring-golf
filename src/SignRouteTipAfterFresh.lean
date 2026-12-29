import SignRouteTipThird
import LowerLeafFresh

/-! A fresh draw preserves the lower search frame. When its parent
modulus is one it also satisfies the shared first insertion contract. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (FreshTip cut addr tipPC)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {l : Layer} {j i : Nat} {r u s t z v y x m w f g b : MachineState} {h : Hash}
open Uniform2752.Digest (Place)
open TopSeek (Kept)
open LowerLeaf.All (Available)
open LowerFrames (lists)

variable {p : Place} {P L : MachineState → Prop} {I : MachineState → Nat → Prop}
  {price : Nat}

theorem Fresh.Reduced.vacant (done : Fresh.Reduced h l g b j i)
    (live : Available l u g) (index : g.getMem 0x2008 = r.getReg .x11)
    (idle : g.getReg .x7 = 0) (empty : EmptyFrame l j b)
    (one : LowerFrames.modulus l (j/2) = 1) :
    Vacant l (addr j) (lists l j) (Fresh.result l h i (r.getReg .x11) (Fresh.limb u i)) b :=
  ⟨(done.exports live index).parsed,done.nonce,done.node,
    (done.exit.frame.regs _ (by decide)).trans idle,empty.dest,empty.start,
    empty.modulus.trans (by rw [one]; rfl),empty.space⟩

/-- Charge the HASH calls once, only on the initial descent. -/
def AfterFresh (h : Hash) (l : Layer) (j i : Nat) (P : MachineState → Prop)
    (price : Nat) (I : MachineState → Nat → Prop) (b : MachineState) (k : Nat) :=
  (k = price ∧ ∃ f g, P f ∧ Kept f g ∧ Fresh.Reduced h l g b j i) ∨ I b k

theorem include_fresh (later : Search h p l (AfterFresh h l j i P price I)) :
    Search h p l (ViaTip l j i P (blocks l + price) (AfterFresh h l j i P price I)) := by
  intro g budget entry env
  rcases entry with ⟨rfl,f,initial,keep,tip⟩|resume
  · obtain ⟨b,run,done⟩ := Fresh.run h tip
    have start : AfterFresh h l j i P price I b price := .inl ⟨rfl,f,g,initial,keep,done⟩
    have tr := done.transfer
    obtain ⟨q,k,left,path,lim,e,stop,more⟩ := later b price start (tr.env env)
    exact ⟨q,blocks l+k,left,run.trans path,by omega,
      ⟨e.base.trans tr.base,e.saved.trans tr.saved,e.count.trans tr.count,tr.frame.trans e.frame⟩,
      stop,fun t again => .inr (more t again)⟩
  · obtain ⟨q,k,left,path,lim,e,stop,more⟩ := later g budget resume env
    exact ⟨q,k,left,path,lim,e,stop,fun t again => .inr (more t again)⟩

def AfterThird (h : Hash) (l : Layer) (r : MachineState) (L : MachineState → Prop) :=
  AfterFresh h l (cut l + 2) 2 (FromParent h l r L)

theorem include_three (later : Search h p l (AfterThird h l r L price I)) :
    Search h p l (AtThird h l r L (blocks l + price) (AfterThird h l r L price I)) :=
  include_fresh later

#print axioms Fresh.Reduced.vacant
#print axioms include_fresh
#print axioms include_three
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip

namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Mark Place)
open Attached (Layer)
open Attached.Route (Request)
open Attached.Route.LowerCall (Search)
open Attached.Route.LowerCall.Tip (AfterThird blocks include_three)
set_option autoImplicit false

theorem Searches.of_three {h : Hash} {entry tree old : MachineState} {mark : Mark}
    {p : Place} {n b : Nat} {seek : Layer → Nat}
    (later : ∀ {d l s}, Request region old d p n b l s → Data entry tree s mark →
      ∃ I, Search h p l (AfterThird h l s (Attached.Route.LowerCall.Loaded l h s) (seek l) I)) :
    Searches h entry tree old mark p n b (fun l => blocks l + (1 + (blocks l + seek l))) := by
  apply Searches.of_third
  intro d l s req data
  obtain ⟨I,search⟩ := later req data
  exact ⟨_,include_three search⟩

theorem three_tip_price (seek : Layer → Nat) :
    lowerPrice (fun l => blocks l + (1 + (blocks l + seek l))) =
      5375283 + seek .ht2 + seek .ht1 + seek .ht0 := by
  rw [parent_price (fun l => blocks l + seek l)]
  simp only [blocks,LowerFrames.choose]
  omega

#print axioms Searches.of_three
#print axioms three_tip_price
end Alias29.U2752.Signer.Scan.VisitData

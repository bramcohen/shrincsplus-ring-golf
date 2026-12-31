import SignRouteTipDescent

/-! A read-only descent can be charged before a lower search without
changing its HASH budget. The resume invariant stays independent. -/
namespace Alias29.U2752.LowerLeaf.All
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
set_option autoImplicit false

theorem Available.after_seek {l : Layer} {u f g : MachineState} (a : Available l u f)
    (keep : TopSeek.Kept f g) : Available l u g :=
  ⟨fun i hi j hj => (congrFun keep.mem _).trans (a.triple i hi j hj),
    fun p lo hi => (congrFun keep.mem _).trans (a.marks p lo hi)⟩
end Alias29.U2752.LowerLeaf.All

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (cut)
open TopSeek (Kept)
open LowerFrames (FreshTip)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {r u s t z v y x m w f g : MachineState} {h : Hash}
open Uniform2752.Digest (Place)
variable {p : Place} {A : Word → Prop} {old decoded : MachineState} {n b : Nat}
  {L : MachineState → Prop} {I : MachineState → Nat → Prop} {price : Nat}

theorem loaded_third (h : Hash) (req : Request A old decoded p n b l r)
    (tab : allCounts (Bitmap.mem r)) :
    ∃ u s t z v y x m w f g k, Run h r s k ∧ k ≤ LowerLeaf.All.blocks l ∧
      Run h s g (blocks l + blocks l + 1) ∧ Loaded l h r u ∧
      TwoTips h l r u s t z v y ∧ PairEntry h l u y x m ∧ Returned h l r u m w f ∧
      Kept f g ∧ FreshTip l g (cut l + 2) 2 ∧ Readback l h r u g 2 := by
  obtain ⟨u,s,t,z,v,y,x,m,w,f,k,first,bound,path,loaded,d,a,out⟩ := loaded_parent h req tab
  obtain ⟨g,step,keep,tip⟩ := out.third a d
  have read := loaded.read ((out.available a d).after_seek keep) tip.bound
  exact ⟨u,s,t,z,v,y,x,m,w,f,g,k,first,bound,path.trans (.steps step),loaded,d,a,out,keep,tip,read⟩

def ViaTip (l : Layer) (j i : Nat) (P : MachineState → Prop)
    (price : Nat) (I : MachineState → Nat → Prop) (g : MachineState) (k : Nat) :=
  (k = price ∧ ∃ f, P f ∧ Kept f g ∧ FreshTip l g j i) ∨ I g k

/-- Move any initial search invariant across a read-only descent.
The cost in ordinary instructions can depend on the path. -/
theorem include_descent {j i : Nat} {P : MachineState → Prop}
    (move : ∀ f, P f → ∃ g c, Steps image f c c g ∧ Kept f g ∧ FreshTip l g j i)
    (later : Search h p l (ViaTip l j i P price I)) :
    Search h p l (fun f k => (k = price ∧ P f) ∨ ViaTip l j i P price I f k) := by
  intro f k entry env
  rcases entry with ⟨rfl,start⟩|resume
  · obtain ⟨g,c,step,keep,tip⟩ := move f start
    have tr : Transfer f g := ⟨keep.regs _ (by decide),congrFun keep.mem _,
      congrFun keep.mem _,fun _ _ => congrFun keep.mem _⟩
    have initial : ViaTip l j i P k I g k := .inl ⟨rfl,f,start,keep,tip⟩
    obtain ⟨q,used,left,path,lim,e,stop,more⟩ := later g k initial (tr.env env)
    exact ⟨q,0+used,left,Run.trans (.steps step) path,by omega,
      ⟨e.base.trans tr.base,e.saved.trans tr.saved,e.count.trans tr.count,tr.frame.trans e.frame⟩,
      stop,fun j again => .inr (more j again)⟩
  · obtain ⟨q,used,left,path,lim,e,stop,more⟩ := later f k resume env
    exact ⟨q,used,left,path,lim,e,stop,fun j again => .inr (more j again)⟩

def FromParent (h : Hash) (l : Layer) (r : MachineState) (L : MachineState → Prop)
    (f : MachineState) : Prop :=
  ∃ u s t z v y x m w, L u ∧ TwoTips h l r u s t z v y ∧
    PairEntry h l u y x m ∧ Returned h l r u m w f

def AtThird (h : Hash) (l : Layer) (r : MachineState) (L : MachineState → Prop) :=
  ViaTip l (cut l + 2) 2 (FromParent h l r L)

theorem include_third (later : Search h p l (AtThird h l r L price I)) :
    Search h p l (AfterParentSeek h l r L price (AtThird h l r L price I)) := by
  unfold AtThird at later ⊢
  refine include_descent ?_ later
  rintro f ⟨u,s,t,z,v,y,x,m,w,_,d,a,out⟩
  obtain ⟨g,step,keep,tip⟩ := out.third a d
  exact ⟨g,42,step,keep,tip⟩

#print axioms LowerLeaf.All.Available.after_seek
#print axioms loaded_third
#print axioms include_descent
#print axioms include_third
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip

namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Mark Place)
open Attached (Layer)
open Attached.Route (Request)
open Attached.Route.LowerCall (Search)
open Attached.Route.LowerCall.Tip (AtThird blocks include_third)
set_option autoImplicit false

theorem Searches.of_third {h : Hash} {entry tree old : MachineState} {mark : Mark}
    {p : Place} {n b : Nat} {seek : Layer → Nat}
    (later : ∀ {d l s}, Request region old d p n b l s → Data entry tree s mark →
      ∃ I, Search h p l (AtThird h l s (Attached.Route.LowerCall.Loaded l h s) (seek l) I)) :
    Searches h entry tree old mark p n b (fun l => blocks l + (1 + seek l)) := by
  apply Searches.of_parent
  intro d l s req data
  obtain ⟨I,search⟩ := later req data
  exact ⟨_,include_third search⟩

#print axioms Searches.of_third
end Alias29.U2752.Signer.Scan.VisitData

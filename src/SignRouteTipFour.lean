import SignRouteTipRightVacant
import SignRouteTipThree

/-! Apply the sibling transition to leaves two and three. All frame
reads come from the original installation through the third reduction. -/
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
open LowerLeaf.All (Available)
open Uniform2752.Digest (Place)

def nextPair (l : Layer) := cut l / 2 + 1

theorem Third.installed (third : Third h l r u f g b)
    (out : Returned h l r u m w f) (atPair : PairEntry h l u y x m)
    (tips : TwoTips h l r u s t z v y) : InstalledPair s b (nextPair l) := by
  intro n pick off ho
  let p := addr n + off
  have facts : 0x92000 ≤ p.toNat ∧ p.toNat < 0xc0000 ∧ p ≠ addr (cut l) ∧
      p ≠ siblingPtr l ∧ p ≠ parentPtr l + 24 ∧ p ≠ parentPtr l ∧ p ≠ grand l + 24 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases pick with rfl|rfl <;> rcases ho with rfl|rfl|rfl|rfl|rfl <;> cases l <;> decide
  obtain ⟨lo,hi,left,right,cur,par,gp⟩ := facts
  exact (third.done.exit.frame.mem p (.inr (by omega))).trans ((congrFun third.kept.mem p).trans
    (out.heap atPair tips p lo hi left right cur par gp))

structure FourTips (h : Hash) (l : Layer) (r u s b c d e q : MachineState) : Prop where
  earlier : ∃ t z v y x m w f g, TwoTips h l r u s t z v y ∧ PairEntry h l u y x m ∧
    Returned h l r u m w f ∧ Third h l r u f g b
  draw : RightDraw h l (nextPair l) (Fresh.result l h 2 (r.getReg .x11) (Fresh.limb u 2))
    b c d e q

theorem Third.fourth (third : Third h l r u f g b)
    (out : Returned h l r u m w f) (atPair : PairEntry h l u y x m)
    (tips : TwoTips h l r u s t z v y) :
    ∃ c d e q k, Steps image b k (k+15) e ∧ k ≤ 68 ∧
      Run h e q (blocks l) ∧ FourTips h l r u s b c d e q := by
  have pair : Siblings l (nextPair l) := by constructor <;> cases l <;> decide
  have root := (third.done.exit.frame.regs .x6 (by decide)).trans
    ((third.kept.regs _ (by decide)).trans (out.controls atPair tips).2.1)
  have empty : Vacant l (addr (2*nextPair l)) (lists l (2*nextPair l))
      (Fresh.result l h 2 (r.getReg .x11) (Fresh.limb u 2)) b := by
    rw [show 2*nextPair l = cut l+2 by cases l <;> decide]
    exact third.vacant
  obtain ⟨c,d,e,q,k,path,bound,run,draw⟩ := pair.run h tips.init.ready
    (third.installed out atPair tips) root empty third.parent third.step
  exact ⟨c,d,e,q,k,path,bound,run,⟨t,z,v,y,x,m,w,f,g,tips,atPair,out,third⟩,draw⟩

theorem FourTips.available (four : FourTips h l r u s b c d e q) : Available l u q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,third⟩ := four.earlier
  exact four.draw.available third.live

theorem FourTips.count (four : FourTips h l r u s b c d e q) :
    slots q = (LowerFrames.offers l).toNat := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,third⟩ := four.earlier
  exact four.draw.transfer.slots_eq.trans third.count

theorem FourTips.index (four : FourTips h l r u s b c d e q) :
    q.getMem 0x2008 = r.getReg .x11 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,third⟩ := four.earlier
  exact four.draw.done.index (four.draw.index.trans third.index)

private theorem fourth_leaf (l : Layer) : leafIndex l (2*nextPair l+1) = 3 := by
  cases l <;> rfl

theorem FourTips.endpoint (four : FourTips h l r u s b c d e q) (built : Loaded l h r u) :
    Fresh.Endpoint h l r u e q 3 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,third⟩ := four.earlier
  have result := four.draw.endpoint built third.live third.index
  rw [fourth_leaf] at result
  exact result

theorem FourTips.vacant (four : FourTips h l r u s b c d e q) :
    Vacant l (addr (cut l+3)) (lists l (cut l+3))
      (Fresh.result l h 3 (r.getReg .x11) (Fresh.limb u 3)) q ∧
      TopHash.parent q = uncle l := by
  obtain ⟨_,_,_,_,_,_,_,_,_,tips,atPair,out,third⟩ := four.earlier
  have result := four.draw.vacant tips.init (third.installed out atPair tips) third.live third.index
  dsimp only at result
  rw [fourth_leaf,show 2*nextPair l+1 = cut l+3 by cases l <;> decide] at result
  exact result

theorem loaded_four (h : Hash) {A : Word → Prop} {old decoded : MachineState}
    {p : Place} {n budget : Nat} (req : Request A old decoded p n budget l r)
    (tab : allCounts (Bitmap.mem r)) :
    ∃ u s b c d e q k, Run h r s k ∧ k ≤ LowerLeaf.All.blocks l ∧
      Run h s q (blocks l + blocks l + 1 + blocks l + blocks l) ∧
      Loaded l h r u ∧ FourTips h l r u s b c d e q ∧ Fresh.Endpoint h l r u e q 3 := by
  obtain ⟨u,s,t,z,v,y,x,m,w,f,g,b,k,first,bound,path,built,tips,atPair,out,third,_⟩ :=
    loaded_three h req tab
  obtain ⟨c,d,e,q,_,step,_,run,four⟩ := third.fourth out atPair tips
  exact ⟨u,s,b,c,d,e,q,k,first,bound,(path.trans (.steps step)).trans run,built,four,
    four.endpoint built⟩

#print axioms Third.fourth
#print axioms FourTips.available
#print axioms FourTips.count
#print axioms FourTips.index
#print axioms FourTips.vacant
#print axioms FourTips.endpoint
#print axioms loaded_four
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip

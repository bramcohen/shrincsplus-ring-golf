import SignRouteTipThree
import SignRoutePairCost

/-! Price the descent from the first parent's seek and the reduction of
leaf two. Retain the same exported words, vacant slot and live caller
state when joining this segment to the original lower request. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open LowerLeaf (Exact)
open LowerFrames (FreshTip cut)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

variable {l : Layer} {r u s t z v y x m w f g b : MachineState} {h : Hash}

theorem Fresh.run_exact (h : Hash) {j i : Nat} (tip : FreshTip l g j i) :
    ∃ b, Exact h g b (drawSteps l) (drawCycles l) (blocks l) ∧ Fresh.Reduced h l g b j i := by
  obtain ⟨b,path,done⟩ := Draw.run_exact h tip.pc tip.ready
  exact ⟨b,path,tip,done⟩

theorem Third.transfer (a : Third h l r u f g b) : Transfer f b := by
  have tr := a.done.transfer
  exact ⟨tr.base.trans (a.kept.regs _ (by decide)),tr.saved.trans (congrFun a.kept.mem _),
    tr.count.trans (congrFun a.kept.mem _),fun q safe =>
      (tr.frame q safe).trans (congrFun a.kept.mem _)⟩

def thirdSteps (l : Layer) := 42 + drawSteps l
def thirdCycles (l : Layer) := 42 + drawCycles l

theorem third_prices (l : Layer) :
    (thirdSteps l, thirdCycles l, blocks l) = match l with
    | .ht0 => (86,218,1)
    | .ht1 => (102,363,2)
    | .ht2 => (102,363,2) := by cases l <;> rfl

/-- Starting at the actual return from the first parent, enter the third
tip and reduce its answer. The endpoint uses the original exported leaf. -/
theorem Returned.third_exact (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) (built : Loaded l h r u) :
    ∃ g b, Exact h f b (thirdSteps l) (thirdCycles l) (blocks l) ∧
      Third h l r u f g b ∧ Fresh.Endpoint h l r u g b 2 := by
  obtain ⟨g,step,keep,tip⟩ := out.third a d
  obtain ⟨b,draw,done⟩ := Fresh.run_exact h tip
  have index : g.getMem 0x2008 = r.getReg .x11 := (congrFun keep.mem _).trans (out.index a d)
  exact ⟨g,b,((Exact.steps step).trans draw).price_eq rfl rfl (Nat.zero_add _),
    done.third keep out a d,done.endpoint built ((out.available a d).after_seek keep) index⟩

def threeBlocks (l : Layer) := pairBlocks l + 1 + blocks l
def threeCycles (l : Layer) := pairCycles l + 215 + thirdCycles l

theorem three_prices (l : Layer) :
    (threeBlocks l, threeCycles l) = match l with
    | .ht0 => (570415,124931549)
    | .ht1 => (917690,211255941)
    | .ht2 => (570418,124932027) := by
  have hashes := congrArg Prod.fst (pair_prices l)
  have cycles := congrArg Prod.snd (pair_prices l)
  change pairBlocks l = _ at hashes
  change pairCycles l = _ at cycles
  unfold threeBlocks threeCycles
  rw [hashes,cycles]
  cases l <;> rfl

/-- One execution through the first two insertions, the first matched
parent, and the reduced answer at the next vacant tip. -/
theorem loaded_three_exact (h : Hash) {A : Word → Prop} {old decoded : MachineState}
    {p : Place} {n budget : Nat} (req : Request A old decoded p n budget l r)
    (tab : allCounts (Bitmap.mem r)) :
    ∃ u s t z v y x m w f g b k c, Exact h r b k c (threeBlocks l) ∧ c ≤ threeCycles l ∧
      Loaded l h r u ∧ TwoTips h l r u s t z v y ∧ PairEntry h l u y x m ∧
      Returned h l r u m w f ∧ Third h l r u f g b ∧ Fresh.Endpoint h l r u g b 2 := by
  obtain ⟨u,s,t,z,v,y,x,m,k,c,path,bound,built,d,a⟩ := loaded_pair_exact h req tab
  obtain ⟨w,f,parent,out⟩ := a.returned d
  obtain ⟨g,b,next,third,leaf⟩ := out.third_exact a d built
  exact ⟨u,s,t,z,v,y,x,m,w,f,g,b,_,_,(path.trans parent).trans next,
    Nat.add_le_add_right (Nat.add_le_add_right bound _) _,built,d,a,out,third,leaf⟩

#print axioms Fresh.run_exact
#print axioms Third.transfer
#print axioms third_prices
#print axioms Returned.third_exact
#print axioms three_prices
#print axioms loaded_three_exact
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip

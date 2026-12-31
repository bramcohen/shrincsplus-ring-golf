import SignRouteTipAfterFresh

/-! The first right subtree supplies leaf two. The HASH result
reaches a vacant destination with its parent's STEP and CUR zero. -/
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
open TopSeek (word Kept)
open LowerLeaf.All (Available)
open LowerFrames (lists)
open Uniform2752.Digest (Place)

structure Third (h : Hash) (l : Layer) (r u f g b : MachineState) : Prop where
  kept : Kept f g
  done : Fresh.Reduced h l g b (cut l + 2) 2
  live : Available l u b
  index : b.getMem 0x2008 = r.getReg .x11
  count : slots b = (LowerFrames.offers l).toNat
  vacant : Vacant l (thirdPtr l) (lists l (cut l + 2))
    (Fresh.result l h 2 (r.getReg .x11) (Fresh.limb u 2)) b
  parent : TopHash.parent b = uncle l
  step : word b (uncle l) 24 = 0
  cursor : word b (uncle l) 28 = 0

theorem Fresh.Reduced.third (done : Fresh.Reduced h l g b (cut l + 2) 2)
    (keep : Kept f g) (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) : Third h l r u f g b := by
  have live := (out.available a d).after_seek keep
  have index : g.getMem 0x2008 = r.getReg .x11 := (congrFun keep.mem _).trans (out.index a d)
  have idle := (keep.regs .x7 (by decide)).trans out.draw.mode
  have heap (q : Word) (lo : 0x92000 ≤ q.toNat) (hi : q.toNat < 0xc0000)
      (left : q ≠ addr (cut l)) (right : q ≠ siblingPtr l)
      (step : q ≠ parentPtr l + 24) (par : q ≠ parentPtr l) (gp : q ≠ grand l + 24) :
      b.getMem q = s.getMem q :=
    (done.exit.frame.mem _ (.inr (by omega))).trans ((congrFun keep.mem q).trans
      (out.heap a d q lo hi left right step par gp))
  have empty : EmptyFrame l (cut l + 2) b := by
    apply emptyFrame d.init (by cases l <;> decide) (by cases l <;> decide) done.node
      (by cases l <;> rfl)
    rintro _ (rfl|rfl|rfl) <;> apply heap <;> cases l <;> decide
  have still : word b (uncle l) 24 = 0 ∧ word b (uncle l) 28 = 0 := by
    apply d.init.ready.idle (j := cut l / 2 + 1) (by cases l <;> decide) (by cases l <;> decide)
    apply heap <;> cases l <;> decide
  have count : slots g = slots f := by
    change (extractWord32 (g.getMem 0xb2010) 0).toNat = (extractWord32 (f.getMem 0xb2010) 0).toNat
    rw [show g.getMem 0xb2010 = f.getMem 0xb2010 from congrFun keep.mem _]
  exact ⟨keep,done,done.available live,done.index index,
    done.transfer.slots_eq.trans (count.trans (out.slots_eq a d)),
    done.vacant live index idle empty (by cases l <;> rfl),
    empty.parent.trans (by cases l <;> rfl),still.1,still.2⟩

theorem loaded_three (h : Hash) {A : Word → Prop} {old decoded : MachineState}
    {p : Place} {n budget : Nat} (req : Request A old decoded p n budget l r)
    (tab : allCounts (Bitmap.mem r)) :
    ∃ u s t z v y x m w f g b k, Run h r s k ∧ k ≤ LowerLeaf.All.blocks l ∧
      Run h s b (blocks l + blocks l + 1 + blocks l) ∧ Loaded l h r u ∧
      TwoTips h l r u s t z v y ∧ PairEntry h l u y x m ∧ Returned h l r u m w f ∧
      Third h l r u f g b ∧ Fresh.Endpoint h l r u g b 2 := by
  obtain ⟨u,s,t,z,v,y,x,m,w,f,g,k,first,bound,path,built,d,a,out,keep,tip,_⟩ :=
    loaded_third h req tab
  have index : g.getMem 0x2008 = r.getReg .x11 := (congrFun keep.mem _).trans (out.index a d)
  obtain ⟨b,draw,done,_,endpoints⟩ := Fresh.loaded h tip built
    ((out.available a d).after_seek keep) index
  exact ⟨u,s,t,z,v,y,x,m,w,f,g,b,k,first,bound,path.trans draw,built,d,a,out,
    done.third keep out a d,endpoints⟩

#print axioms Fresh.Reduced.third
#print axioms loaded_three
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip

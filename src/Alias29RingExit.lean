import Alias29JointFound
import Alias29RingReturn
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200

open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

open Digest FieldTree.Sr FieldTree.Sr.Path
noncomputable section
variable {s t u : MachineState} {x : Accepted} {y : List Nat × Node} {r : ResultPair}

def finishClob := Reg.x18 :: Startup.callerClob
def exitRange (x : Accepted) := [(0x1a40, 0x1a48), (mnodeA 0, mnodeA (height x))]
def takePath (x : Accepted) (p : VT × VT) := openPair p (route (height x) (leafIndex x))
def Selected (x : Accepted) (s : MachineState) (r : ResultPair) : Prop :=
  match r with
  | none => s.getReg .x16 = 0#64
  | some (p,_) => s.getReg .x16 = 1#64 ∧
      NodeRegs s .x10 .x11 .x12 p.1.val ∧ NodeRegs s .x13 .x14 .x15 p.2.val ∧
      NonceAt s 4 (takePath x p).2 ∧
      ∀ k < height x, NodeAt s (BitVec.ofNat 64 (mnodeA k)) ((takePath x p).1.getD k 0)

structure Jump (x : Accepted) (s t u : MachineState) (r : ResultPair) : Prop where
  toPC : u.pc = 0x33c4#64
  out : u.getReg .x5 = BitVec.ofNat 64 (below s+80)
  regs : RegsPreserved finishClob t u
  mem : MemEqOutside (exitRange x) t u
  value : Selected x u r

theorem branch (s : MachineState) (h : s.pc = pc 240) :
    ∃ v, Steps Sign.image s 2 2 v ∧ v.pc = (if s.getReg .x10 == 0#64 then pc 268 else pc 242) ∧
      v.getReg .x16 = s.getReg .x10 ∧ RegsPreserved [.x16] s v ∧ (∀ a,v.getMem a=s.getMem a) := by
  exact ⟨_,symRun_sound Path.bQ (bsAt 240 2 (by decide)) s h trivial,rfl,rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem jumpNone (a : Returned x y s t none) :
    ∃ u, Steps Sign.image t 4 4 u ∧ Jump x s t u none := by
  obtain ⟨v,st,vpc,v16,reg,mem⟩ := branch t a.pcRet
  have ret : t.getReg .x10 = 0#64 := a.result
  rw [ret] at vpc
  have h := symRun_sound Path.bF (bsAt 268 2 (by decide)) v vpc trivial
  have g : RegsPreserved [.x5] v (Path.bF.res.toState v) := SymState.regsPreserved rfl v _
  refine ⟨_,st.trans h,⟨rfl,?_,reg.trans g (by decide) (by decide),fun q _ => mem q,?_⟩⟩
  · change v.getReg .x2 + 80#64 = _
    rw [reg _ (by decide),a.sp,bv_ofNat_add _ 80]
  · exact (g _ (by decide)).trans (v16.trans ret)

theorem jumpSome (p : VT × VT) (ans : BitVec 256) (a : Returned x y s t (some (p,ans))) :
    ∃ u, Steps Sign.image t (18+12*height x) (18+12*height x) u ∧ Jump x s t u (some (p,ans)) := by
  obtain ⟨v,st,vpc,v16,reg,mem⟩ := branch t a.pcRet
  obtain ⟨ret,hp,_⟩ := a.result
  rw [ret] at vpc
  have fit' := fit x
  obtain ⟨l,j⟩ := fit'
  have hh : heap (height x)%8=0 ∧ 0x5000 ≤ heap (height x) ∧ heap (height x)+0x1000 ≤ MS_STATE ∧
      full (ftsShape (height x)) (height x) = true := by
    generalize height x = k at l j ⊢
    interval_cases k <;> decide +kernel
  have e : height x = (height x - 1)+1 := by omega
  have pair : PairAt v (BitVec.ofNat 64 (heap (height x))) (ftsShape (height x)) p := by
    exact ⟨hp.fit,sameVT mem hp.left,sameVT mem hp.right⟩
  obtain ⟨u,q,pc',out,status,left,right,regs,m,nonce,path⟩ := runFound v vpc (n:=height x-1) (by omega)
    (by rw [←e];exact hh.2.2.2) (by rw [←e];exact leaf_bound x) hh.1 hh.2.1 hh.2.2.1 pair
    ((reg _ (by decide)).trans a.sp) ((reg _ (by decide)).trans a.pointer) ((reg _ (by decide)).trans a.address)
  rw [← e] at q path nonce m
  have r := st.trans q
  rw [show 2 + (7 + 12 * height x + 9) = 18 + 12 * height x by omega] at r
  exact ⟨u,r,pc',out,reg.trans regs (by decide) (by decide),fun z hz => (m z hz).trans (mem z),status,left,right,nonce,path⟩
#print axioms jumpSome
end
end Alias29.Images.Ring

import Alias29RingCaps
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

open FieldTree.Sr (StackMS MS_TAB_END)
structure Origin (s : MachineState) (key : BitVec 128) (h : Nat) : Prop where
  pcOk : s.pc = pc 0
  sp : StackMS s 112
  high : (s.getReg .x2).toNat ≤ Pre.RO_MS
  seed : SkSeedInMem s key
  size : Height h
  word : s.getMem 4376#64 = BitVec.ofNat 64 h
  metaBytes : At s 16775792 Images.ro

variable {s t : MachineState} {key : BitVec 128} {h : Nat}
theorem Origin.keep (a : Origin s key h) (z : Word)
    (b : z.toNat < 4096 ∨ 4120 ≤ z.toNat ∧ z.toNat < MS_TAB_END ∨ Pre.RO_MS ≤ z.toNat) :
    (beginAt s).getMem z = s.getMem z := by
  have m := (entry s a.pcOk a.sp).2.2.2.2.2.2.2.2.2.2.2.2
  apply m
  have := a.high
  have := a.sp.2.1
  simp only [List.forall_mem_cons,stk,List.not_mem_nil,false_implies,implies_true,and_true]
  unfold Pre.RO_MS MS_TAB_END at *
  omega
theorem Origin.rodata (a : Origin s key h) : At (beginAt s) 16775792 ro := by
  apply Caller.High.keep (n:=Pre.RO_MS) _ a.metaBytes (by decide) (by rw [ro,unpack_len];decide)
  exact fun z e => a.keep _ (.inr (.inr e))

def Origin.plan (a : Origin s key h) : Plan :=
  ⟨header (s.getMem 4320#64),key,h,a.size,item (beginAt s),s.getMem 5160#64,caps a.rodata⟩

theorem Origin.cursor (a : Origin s key h) :
    ∃ t j, Steps Sign.image s j j t ∧ j ≤ 1008 ∧ a.plan.Cursor 45 (fun _ => 0) t ∧
      ∃ u, Row (beginAt s) 46 u ∧ t.mem = u.mem ∧ RegsPreserved [.x3,.x8,.x9,.x19,.x20,.x30] u t := by
  obtain ⟨f,q,b,w,_,_,op,len,dst,hh,zero,_⟩ := entry s a.pcOk a.sp
  obtain ⟨u,j,r,l,x⟩ := forward q b w 46 le_rfl
  obtain ⟨v,e,p,src,tar,sl,pt,idx,rad,rv,m⟩ := initial x.p x.r
  have keep (z : Word) (hz : z.toNat < 5184) : v.getMem z = (beginAt s).getMem z := by
    rw [MachineState.getMem,m]
    exact x.other z (by
      intro i hi h
      subst z;rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hz;omega)
  have lo (z : Word) (hz : z.toNat < 4096 ∨ 4120 ≤ z.toNat ∧ z.toNat < 5184) :
      v.getMem z = s.getMem z := (keep _ (by omega)).trans (a.keep _ (by unfold MS_TAB_END;omega))
  refine ⟨_,_,(f.trans r).trans e,by omega,⟨p,by decide,?_,rad,(rv _ (by decide)).trans x.w,
    pt,idx,src,tar,sl,?_,?_⟩,u,x,m,rv⟩
  · exact ⟨(rv _ (by decide)).trans ((x.regs _ (by decide)).trans op),(rv _ (by decide)).trans x.r.2.2.1,
      (rv _ (by decide)).trans ((x.regs _ (by decide)).trans len),(rv _ (by decide)).trans ((x.regs _ (by decide)).trans dst),
      (keep _ (by decide)).trans hh,(keep _ (by decide)).trans zero⟩
  · refine ⟨fun _ => ⟨(lo _ (by decide)).trans a.seed.1,(lo _ (by decide)).trans a.seed.2⟩,fun b => False.elim (Plan.guardNe b)⟩
  · refine ⟨(lo _ (by decide)).trans a.word,lo _ (by decide),?_⟩
    intro i hi
    rw [MachineState.getMem,m];exact x.saved i hi
#print axioms Origin.cursor
end Alias29.Images.Ring

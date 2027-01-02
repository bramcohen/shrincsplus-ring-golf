import Alias29RingChild
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
section
section
section
def loadClob := [Reg.x6,.x7,.x13,.x14,.x15,.x16,.x17,.x18,.x28]
def Here (s : MachineState) (base j : Nat) (x : Node) :=
  Valid (base+j*32) ∧ AtNode s (base+j*32) x

theorem childAddr {s : MachineState} {j base : Nat} {r : Reg}
    (b : s.getReg .x19 = BitVec.ofNat 64 base)
    (h : s.getReg r = BitVec.ofNat 64 j) :
    s.getReg .x19 + (s.getReg r <<< (5:Nat)) = BitVec.ofNat 64 (base+j*32) := by
  rw [b,h,Tree.shl_ofNat,BitVec.ofNat_add]
  rfl
theorem addrAcc {a : Nat} (h : Valid a) :
    accessValid (BitVec.ofNat 64 a) 8 = true ∧
    accessValid (BitVec.ofNat 64 (a+8)) 8 = true ∧ accessValid (BitVec.ofNat 64 (a+16)) 8 = true := by
  obtain ⟨x,y⟩ := h
  exact ⟨Pre.accN0 (by omega) (by omega),Pre.accN0 (by omega) (by omega),Pre.accN0 (by omega) (by omega)⟩

theorem getChildren {s : MachineState} {base i j : Nat} {x y : Node} (hp : s.pc = pc 125)
    (b : s.getReg .x19 = BitVec.ofNat 64 base) (l : s.getReg .x6 = BitVec.ofNat 64 i)
    (r : s.getReg .x7 = BitVec.ofNat 64 j) (a : Here s base i x) (d : Here s base j y) :
    ∃ t, Steps Sign.image s 11 11 t ∧ t.pc = pc 136 ∧
      NodeRegs t .x13 .x14 .x15 x ∧ NodeRegs t .x16 .x17 .x18 y ∧
      t.getReg .x28 = s.getReg .x4 + s.getReg .x24 ∧
      RegsPreserved loadClob s t ∧ t.mem = s.mem := by
  have e := childAddr b l
  have f := childAddr b r
  obtain ⟨a1,a2,a3⟩ := addrAcc a.1
  obtain ⟨d1,d2,d3⟩ := addrAcc d.1
  have g := run 125 11 loadPair (by decide) s hp (by
    simp only [Result.toState_getMem, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, Result.toState_getReg, RegFile.get, memEval, loadPair.res, and_true, true_and]
    simp only [show (5#64).toNat%64 = 5 from rfl,e,f,bv_ofNat_add,BitVec.add_zero,a1,a2,a3,d1,d2,d3,and_self])
  refine ⟨_,g,rfl,?_,?_,rfl,SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [NodeRegs,Result.toState_getReg,loadPair.res,E.eval,RegFile.get,BinOp.eval,
      show (5#64).toNat%64 = 5 from rfl,e,BitVec.add_zero]
    exact a.2
  · simp only [NodeRegs,Result.toState_getReg,loadPair.res,E.eval,RegFile.get,BinOp.eval,
      show (5#64).toNat%64 = 5 from rfl,f,BitVec.add_zero]
    exact d.2
#print axioms getChildren
end

def seedIn (u : BitVec 128) : Node := u.zeroExtend 129
theorem seedInParts (a : BitVec 128) :
    nodeLo0 (seedIn a) = a.extractLsb' 0 64 ∧ nodeLo1 (seedIn a) = a.extractLsb' 64 64 ∧ hi (seedIn a) = 0#64 := by
  have small : (seedIn a).toNat = a.toNat := by
    simp only [seedIn,BitVec.toNat_setWidth];omega
  refine ⟨?_,?_,?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [nodeLo0,BitVec.extractLsb'_toNat,small]
  · apply BitVec.eq_of_toNat_eq
    simp only [nodeLo1,BitVec.extractLsb'_toNat,small]
  · simp only [hi,nodeHiBit,BitVec.getLsbD,small,Nat.testBit_eq_decide_div_mod_eq]
    split
    · next e => simp only [decide_eq_true_eq] at e;omega
    · rfl

theorem getSeedInput {s : MachineState} {u : BitVec 128} (hp : s.pc = pc 94) (a : SkSeedInMem s u) :
    ∃ t, Steps Sign.image s 6 6 t ∧ t.pc = pc 100 ∧
      NodeRegs t .x13 .x14 .x15 (seedIn u) ∧ t.getReg .x28 = s.getReg .x4 + BitVec.ofNat 64 (256*35) ∧
      RegsPreserved loadClob s t ∧ t.mem = s.mem := by
  have g := run 94 6 loadSeed (by decide) s hp (by simp [Result.obligs,loadSeed.res,Oblig.all])
  obtain ⟨x,y,h⟩ := seedInParts u
  exact ⟨_,g,rfl,⟨a.1.trans x.symm,a.2.trans y.symm,h.symm⟩,rfl,SymState.regsPreserved rfl _ _,rfl⟩

structure Prime (p : Info) (s : MachineState) (i : Nat) : Prop where
  pos : s.pc = pc 91
  port : Port s p.hdr
  r : s.getReg .x3 = 131#64
  want : s.getReg .x29 = p.want
  slot : s.getReg .x30 = BitVec.ofNat 64 p.slot
  g : s.getReg .x31 = p.guard
  index : s.getReg .x22 = BitVec.ofNat 64 i
  lim : s.getReg .x23 = 2049#64
  init : (s.getReg .x22 <<< (14:Nat)) + s.getReg .x27 = BitVec.ofNat 64 p.base
  size : i < 2049

def Supply (p : Info) (s : MachineState) (i : Nat) : Begin → Prop
  | .pair x y n => p.guard = 0#64 ∧ n ≤ 35 ∧ s.getReg .x24 = BitVec.ofNat 64 (256*n) ∧
      ∃ base, s.getReg .x19 = BitVec.ofNat 64 base ∧
        Here s base (2*i%2049) x ∧ Here s base ((2*i+1)%2049) y
  | .seed x => p.guard ≠ 0#64 ∧ ∃ u, SkSeedInMem s u ∧ x = seedIn u

def siteClob := Reg.x4 :: loadClob
variable {s t : MachineState} {p : Info} {i : Nat} {b : Begin}
theorem prepared (h : Prime p s i) (g : RegsPreserved siteClob s t) (m : t.mem = s.mem)
    (q : t.getReg .x4 = BitVec.ofNat 64 p.base) (d : Launched t b) (hn : b.degree ≤ 35)
    (e : t.getReg .x28 = t.getReg .x4 + BitVec.ofNat 64 (256*b.degree)) : Launch p t b := by
  obtain ⟨op,a,c,z,l,r⟩ := h.port
  refine ⟨d,⟨q,(g _ (by decide)).trans h.want,(g _ (by decide)).trans h.slot,(g _ (by decide)).trans h.g⟩,
    ⟨(g _ (by decide)).trans op,(g _ (by decide)).trans a,(g _ (by decide)).trans c,
      (g _ (by decide)).trans z,?_,?_⟩,?_,hn⟩
  · rw [MachineState.getMem,m];exact l
  · rw [MachineState.getMem,m];exact r
  · rw [e,q,Info.serial,BitVec.ofNat_add]
#print axioms getSeedInput
end

variable {s t : MachineState} {p : Info} {i : Nat} {b : Begin}

theorem moveHere {base j : Nat} {x : Node} (a : Here s base j x) (m : t.mem = s.mem) :
    Here t base j x := by
  simp only [Here,AtNode,NodeAt,MachineState.getMem,m]
  exact a
theorem startBody (h : Prime p s i) (d : Supply p s i b) :
    ∃ t j, Steps Sign.image s j j t ∧ j ≤ 20 ∧ Launch p t b ∧ RegsPreserved siteClob s t ∧ t.mem = s.mem := by
  have e := run 91 3 selectBody (by decide) s h.pos trivial
  let a := selectBody.res.toState s
  have c : a.pc = if s.getReg .x31 == 0#64 then pc 119 else pc 94 := rfl
  rw [h.g] at c
  have j : RegsPreserved [.x4] s a := SymState.regsPreserved rfl _ _
  have base : a.getReg .x4 = BitVec.ofNat 64 p.base := h.init
  cases b with
  | seed x =>
    obtain ⟨w,u,ss,rfl⟩ := d
    rw [if_neg (by simpa using w)] at c
    have aa : SkSeedInMem a u := ⟨ss.1,ss.2⟩
    obtain ⟨z,k,hp,v,sv,r,m⟩ := getSeedInput c aa
    have rr : RegsPreserved siteClob s z := by
      intro q hq
      simp only [siteClob,List.mem_cons] at hq
      exact (r q (fun b => hq (.inr b))).trans (j q (by simp;tauto))
    refine ⟨_,_,e.trans k,by decide,prepared h rr m ((r _ (by decide)).trans base) ⟨hp,v⟩ le_rfl ?_,rr,m⟩
    rw [sv,r .x4 (by decide)];rfl
  | pair x y n =>
    obtain ⟨w,nl,h24,buf,u,f,g⟩ := d
    rw [w,if_pos (by decide)] at c
    obtain ⟨v,l,z,le,hp,lx,ly,m,mem⟩ := childPair a c h.lim h.size h.index
    have vr : RegsPreserved [.x4,.x6,.x7] s v := by
      intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      exact (m q (by simp [tmp];tauto)).trans (j q (by simp;tauto))
    have vv : v.mem = s.mem := mem
    obtain ⟨t,tv,q,ax,ay,sr,r,mt⟩ := getChildren hp ((vr _ (by decide)).trans u) lx ly (moveHere f vv) (moveHere g vv)
    have rr : RegsPreserved siteClob s t := by
      intro q hq
      simp only [siteClob,loadClob,List.mem_cons,List.not_mem_nil,or_false] at hq
      exact (r q (by simp only [loadClob,List.mem_cons,List.not_mem_nil,or_false];tauto)).trans (vr q (by simp;tauto))
    have bt := (r .x4 (by decide)).trans ((m _ (by decide)).trans base)
    refine ⟨_,_,(e.trans z).trans tv,?_,prepared h rr (mt.trans vv) bt ⟨q,ax,ay,(rr _ (by decide)).trans h.r⟩ nl ?_,rr,mt.trans vv⟩
    · change 3+l+11 ≤ 20;omega
    · rw [sr,r .x4 (by decide),vr .x24 (by decide),h24];rfl
#print axioms startBody
end

structure WriteTo (s : MachineState) (a i w : Nat) : Prop where
  data : Valid a
  bound : w ≤ 2049
  lt : i < w
  dst : s.getReg .x20 = BitVec.ofNat 64 a
  width : s.getReg .x21 = BitVec.ofNat 64 w
  pos : s.getReg .x22 = BitVec.ofNat 64 i

structure Committed (s t : MachineState) (a i w : Nat) (x : Node) : Prop where
  pcNext : t.pc = if i+1 < w then pc 91 else pc 209
  addr : t.getReg .x20 = BitVec.ofNat 64 (a+32)
  inc : t.getReg .x22 = BitVec.ofNat 64 (i+1)
  regs : RegsPreserved [.x20,.x22] s t
  word : Written s t a True x

theorem saveFinal {s : MachineState} {a i w : Nat} {x : Node} (pc0 : s.pc = pc 203)
    (d : WriteTo s a i w) (u : NodeRegs s .x13 .x14 .x15 x) :
    ∃ t, Steps Sign.image s 6 6 t ∧ Committed s t a i w x := by
  obtain ⟨v,wb,ib,dt,dd,di⟩ := d
  obtain ⟨v0,v1,v2⟩ := addrAcc v
  have r := run 203 6 commit (by decide) _ pc0 (by
    simp only [Result.toState_getMem, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, Result.toState_getReg, RegFile.get, memEval, commit.res, and_true, true_and]
    simp only [dt,bv_ofNat_add,BitVec.add_zero,v0,v1,v2,and_self])
  refine ⟨_,r,?_,?_,?_,SymState.regsPreserved rfl s _,valueWrite trivial v ?_⟩
  · change (if (s.getReg .x22+1#64).ult (s.getReg .x21) then pc 91 else pc 209) = _
    simp only [di,dd,BitVec.ult,BitVec.toNat_add,BitVec.toNat_ofNat,decide_eq_true_eq]
    split <;> split <;> first | rfl | omega
  · change s.getReg .x20 + 32#64 = _
    rw [dt,BitVec.ofNat_add]
  · change s.getReg .x22 + 1#64 = _
    rw [di,BitVec.ofNat_add]
  · intro z
    obtain ⟨x0,x1,x2⟩ := u
    simp only [Result.toState_getMem,commit.res,memEval,Addr.eval,E.eval,dt,bv_ofNat_add,BitVec.add_zero,x0,x1,x2]
    rfl
#print axioms saveFinal
end Alias29.Images.Ring

import Alias29RingLoad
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
end Alias29.Images.Ring

import RankFrontData
import RankProductScan

/-! §3.4. Set up the product scan and both digit streams. The register
assignment matches the example residual routine's x5/x6 remainder.
x23 is the layer, and x29 (draw quotient) is preserved. Code may be
relocated. The control table is at 0xfeb300 as proved by RankFrontLayout. -/

namespace Alias29.U2752.RankFront
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.Rank.WordScan SuffixBank
set_option autoImplicit false
set_option maxRecDepth 6000

/-- First copy both remainder limbs, since the target overwrites x6.
LUI and ADDI use 0xfeb and 0x300. The four LD offsets fit in 12 bits.
All layers have eleven left digits and 10 + (layer & 1) right digits. -/
def setup : List (BitVec 32) := [
  0x00028513, 0x00030593,             -- mv x10,x5 and mv x11,x6
  0x00feb9b7, 0x30098993,             -- li x19,0xfeb300
  0x005b9613, 0x00c989b3,             -- add 32*x23
  0x0009b303, 0x0089b403,             -- load 8V, left table
  0x0109b483, 0x0189b983,             -- load right table, descriptors
  0x00004a37, 0x00b00a93,             -- li x20,0x4000 and li x21,11
  0x001bfb13, 0x00ab0b13]             -- x22 = 10 + (x23 & 1)

abbrev setupRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x23) (.c 5#64))
  ⟨⟨{ RegFile.init with r6 := (.ld (.bin .add e0 (.c 0xfeb300#64))), r8 := (.ld (.bin .add e0 (.c 0xfeb308#64))), r9 := (.ld (.bin .add e0 (.c 0xfeb310#64))), r10 := (.reg .x5), r11 := (.reg .x6), r12 := e0, r19 := (.ld (.bin .add e0 (.c 0xfeb318#64))), r20 := (.c 0x4000#64), r21 := (.c 11#64), r22 := (.bin .add (.bin .and (.reg .x23) (.c 1#64)) (.c 10#64)) }, [], [.valid ⟨(some e0), 0xfeb318#64⟩ 8, .valid ⟨(some e0), 0xfeb310#64⟩ 8, .valid ⟨(some e0), 0xfeb308#64⟩ 8, .valid ⟨(some e0), 0xfeb300#64⟩ 8]⟩, (.c 0x1038#64), .endOfCode, 14, 14⟩
theorem setupRun : (symRun {} setup 0x1000#64 15) = some setupRun.res := by rfl

def wordAt (layer : Word) (j : Nat) := (layer <<< (5 : Nat)) + BitVec.ofNat 64 (start+8*j)

theorem address : ∀ l j : Fin 4,
    let p := wordAt (BitVec.ofNat 64 l.val) j.val
    p = BitVec.ofNat 64 (locator l + 8*j.val) ∧ accessValid p 8 = true := by
  decide +kernel

def writes : List Reg := [.x6,.x8,.x9,.x10,.x11,.x12,.x19,.x20,.x21,.x22]

structure Cursors (t : MachineState) (l : Fin 4) : Prop where
  descriptors : t.getReg .x19 = BitVec.ofNat 64 (desc l)
  out : t.getReg .x20 = BitVec.ofNat 64 output
  first : t.getReg .x21 = BitVec.ofNat 64 (SuffixBank.first l)
  second : t.getReg .x22 = BitVec.ofNat 64 (SuffixBank.second l)

variable {im : Image} {s t : MachineState} {l : Fin 4}

def AtTables (t : MachineState) (l : Fin 4) :=
  RankProduct.Tables t (addr bank (slot l false 0)) (addr bank (slot l true 0))
    (build (Rank.left (widths l))).table (build (Rank.right (widths l))).table

structure Prepared (s t : MachineState) (l : Fin 4) : Prop where
  pc : t.pc = s.pc + 56#64
  regs : RegsPreserved writes s t
  mem : ∀ a, t.getMem a = s.getMem a
  scale : t.getReg .x6 = BitVec.ofNat 64 (8 * (target l).toNat)
  lo : t.getReg .x10 = s.getReg .x5
  hi : t.getReg .x11 = s.getReg .x6
  cursors : Cursors t l
  tables : AtTables t l

private theorem scaled : ∀ l : Fin 4, header l 0 =
    BitVec.ofNat 64 (8 * (target l).toNat) := by decide +kernel

theorem prepare (hc : CodeAt im s.pc setup) (h : Loaded s)
    (index : s.getReg .x23 = BitVec.ofNat 64 l.val) :
    ∃ t, Steps im s 14 14 t ∧ Prepared s t l := by
  have valid (j : Fin 4) : accessValid (wordAt (s.getReg .x23) j.val) 8 = true := by
    rw [index]
    exact (address l j).2
  have ok : setupRun.res.obligs s := ⟨valid 3, valid 2, valid 1, valid 0⟩
  have go := symRun_reloc setupRun rfl hc s rfl ok
  rw [show setupRun.res.pc.eval s = 0x1000#64 + 56#64 by rfl, bv_reloc_pc0] at go
  have read (j : Fin 4) : s.getMem (wordAt (s.getReg .x23) j.val) = header l j.val := by
    rw [index, (address l j).1]
    exact h.locate _ _ j.isLt
  have cnt : (s.getReg .x23 &&& 1#64) + 10#64 = BitVec.ofNat 64 (second l) := by
    rw [index]
    fin_cases l <;> rfl
  have a := h.present.atRef (SuffixBank.left l)
  have b := h.present.atRef (SuffixBank.right l)
  refine ⟨_,go,rfl,SymState.regsPreserved rfl _ _,fun _ => rfl,(read 0).trans (scaled l),
    rfl,rfl,⟨read 3,rfl,?_,cnt⟩,read 1,read 2,
    ⟨a.aligned,a.fits,a.word⟩,⟨b.aligned,b.fits,b.word⟩⟩
  rw [(shape l).2.1]
  rfl

#print axioms address
#print axioms prepare
end Alias29.U2752.RankFront

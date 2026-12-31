import RankFrontData
import RankProductScan
namespace Alias29.U2752.RankFront
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.Rank.WordScan SuffixBank
set_option autoImplicit false
set_option maxRecDepth 6000
def setup : List (BitVec 32) := [
 0x00028513, 0x00030593,
 0x00feb9b7, 0x30098993,
 0x005b9613, 0x00c989b3,
 0x0009b303, 0x0089b403,
 0x0109b483, 0x0189b983,
 0x00004a37, 0x00b00a93,
 0x001bfb13, 0x00ab0b13]
shrincs_block setupRun := symRun {} setup 0x1000#64 15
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

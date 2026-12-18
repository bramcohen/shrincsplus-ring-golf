import Alias29RingLoop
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

theorem fifth (old : Word) (c d : BitVec 8) :
    extractByte (replaceByte (replaceByte old 5 c) 6 d) 5 = c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i l
  rw [extractByte_getLsbD]
  have lim : 5*8+i < 64 := by omega
  have low : 5*8+i < 6*8 := by omega
  have ge : ¬ 5*8+i < 5*8 := by omega
  have bb : (0xff#64).getLsbD i = true := by interval_cases i <;> decide
  simp [replaceByte,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_not,BitVec.getLsbD_or,BitVec.getLsbD_and,
    BitVec.getLsbD_setWidth,lim,low,ge,l,bb]
  interval_cases i <;> simp
theorem tableCaps : ∀ j : Fin 45, (ro[712+j.val]?).getD 0 = BitVec.ofNat 8 (cap j.val) := by decide +kernel
theorem readCaps {s : MachineState} (h : At s 16775792 ro) (j : Nat) (l : j < 45) :
    s.getByte (capAt j) = BitVec.ofNat 8 (cap j) := by
  have b : 712+j < ro.length := by rw [ro,unpack_len];omega
  have e := tableCaps ⟨j,l⟩
  change (ro[712+j]?).getD 0 = _ at e
  rw [List.getElem?_eq_getElem b,Option.getD_some] at e
  rw [capAt,show 0xfffd38+j = 16775792+(712+j) by omega,h _ b]
  exact e
theorem caps {s : MachineState} (h : At s 16775792 ro) (j : Nat) (l : j < 45) :
    capW (item s j) = BitVec.ofNat 64 (256*cap j) := by
  have a : (BitVec.ofNat 8 (cap j)).zeroExtend 64 = BitVec.ofNat 64 (cap j) := by
    apply BitVec.eq_of_toNat_eq
    have := capBound j
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
  rw [capW,item,packed,fifth,readCaps h j l,a,Tree.shl_ofNat,Nat.mul_comm]
  rfl
#print axioms caps
end Alias29.Images.Ring

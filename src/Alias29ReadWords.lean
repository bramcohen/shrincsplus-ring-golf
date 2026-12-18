import Alias29SignData
namespace Alias29.Images
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 300000
theorem word32 (s : MachineState) (a : Nat) (v : BitVec 32) (hal : a%4=0)
    (hb : a+4 < 2^64) (h : ∀ j < 4, s.getByte (BitVec.ofNat 64 (a+j)) = v.extractLsb' (8*j) 8) :
    s.getWord32 (BitVec.ofNat 64 a) = v := by
  let b := alignToDword (BitVec.ofNat 64 a)
  have ha : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have he : b.toNat = a-a%8 := by rw [alignToDword_toNat,ha]
  have h8 : b.toNat%8 = 0 := by rw [he];omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i/8 < 4 := by omega
  have e := h (i/8) hj
  have g := getByte_aligned_eq s b h8 0 (a%8+i/8) (by omega) (by rw [he];omega)
  rw [show b.toNat + (8*0+(a%8+i/8)) = a+i/8 by rw [he];omega,
      show BitVec.ofNat 64 (8*0) = 0#64 from rfl, BitVec.add_zero] at g
  have eq := congrArg (fun u : Byte => u.getLsbD (i%8)) (g.symm.trans e)
  have hh : i%8 < 8 := Nat.mod_lt _ (by decide)
  simp only [extractByte_getLsbD,BitVec.getLsbD_extractLsb',hh,decide_true,Bool.true_and] at eq
  rw [show 8*(i/8)+i%8 = i by omega] at eq
  unfold MachineState.getWord32 extractWord32
  simp only [BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,hi,decide_true,Bool.true_and,
    BitVec.getLsbD_ushiftRight,byteOffset_eq,ha]
  rw [show a%8 /4*32+i=(a%8+i/8)*8+i%8 by omega]
  exact eq

theorem word64 (s : MachineState) (a : Nat) (v : Word) (hal : a%8=0)
    (hb : a+8 < 2^64) (h : ∀ j < 8, s.getByte (BitVec.ofNat 64 (a+j)) = v.extractLsb' (8*j) 8) :
    s.getMem (BitVec.ofNat 64 a) = v := by
  have ha : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i/8 < 8 := by omega
  have e := h (i/8) hj
  have g := getByte_aligned_eq s (BitVec.ofNat 64 a) (by rw [ha,hal]) 0 (i/8) hj (by rw [ha];omega)
  rw [ha,show 8*0+i/8 = i/8 by omega,
      show BitVec.ofNat 64 (8*0) = 0#64 from rfl, BitVec.add_zero] at g
  have eq := congrArg (fun u : Byte => u.getLsbD (i%8)) (g.symm.trans e)
  have hh : i%8 < 8 := Nat.mod_lt _ (by decide)
  simp only [extractByte_getLsbD,BitVec.getLsbD_extractLsb',hh,decide_true,Bool.true_and] at eq
  rw [show 8*(i/8)+i%8 = i by omega,show i/8*8+i%8 = i by omega] at eq
  exact eq
#print axioms word32
end Alias29.Images

import Alias29Query
import Alias29HotFrame
import Alias29Map
import Alias29HotLayout
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Alias29.Digest
set_option maxHeartbeats 16000
set_option maxRecDepth 3200
def answer (a : BitVec 256) : Answer := ⟨a.toNat,a.isLt⟩
def xv (a : BitVec 256) : Word := (a.extractLsb' 78 50).zeroExtend 64
def xw (a : BitVec 256) : Word := (a.extractLsb' 130 62).zeroExtend 64
def xz (a : BitVec 256) : Word := (a.extractLsb' 193 63).zeroExtend 64
def xraw (a : BitVec 256) : Word := a.extractLsb' 0 64
theorem xv_nat (a : BitVec 256) : (xv a).toNat = (limbs (answer a)).2.1.val := by
 rw [limbV,xv,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.extractLsb'_toNat,
     Nat.shiftRight_eq_div_pow];rfl
theorem xw_nat (a : BitVec 256) : (xw a).toNat = (limbs (answer a)).2.2.1.val := by
 rw [limbW,xw,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.extractLsb'_toNat,
     Nat.shiftRight_eq_div_pow];rfl
theorem xz_nat (a : BitVec 256) : (xz a).toNat = (limbs (answer a)).2.2.2.val := by
 rw [limbZ,xz,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.extractLsb'_toNat,
     Nat.shiftRight_eq_div_pow]
 have hb := a.isLt
 rw [Nat.mod_eq_of_lt (show a.toNat/2^193 < 2^63 by omega)]
 rfl
theorem xraw_nat (a : BitVec 256) : (xraw a).toNat = (answer a).val%2^64 := by
 rw [xraw,BitVec.extractLsb'_toNat,Nat.shiftRight_zero];rfl
end Alias29.Images.Hot

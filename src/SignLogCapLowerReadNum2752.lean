import SignLogCapLowerTable2752
import SignLogCapLowerApart2752
import SignLowerTipIndex

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count cut addr)
open Uniform2752.JoinLabel (divisor)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

open LowerFrames (addr_nat base count_le w leafIndex leafIndex_lt)
variable {j : Nat} {l : Layer} {x : Word}

theorem narrow (h : x.toNat < 2^32) : (x.truncate 32).zeroExtend 64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_setWidth]
  omega

theorem heads_num (hi : j < count l) :
    (heads l j).toNat = (lists l j).toNat + 32*capacity l j := by
  have := head_num hi ⟨0,by decide⟩
  change (heads l j + 0#64).toNat = (lists l j).toNat + 32*capacity l j + 4*0 at this
  rw [BitVec.add_zero] at this
  exact this

theorem md_small (hi : j < count l) : (divisor (modulus l j)).toNat < 2^32 := by
  have h : modulus l j ≤ 512 := by
    cases l <;> simp only [modulus,schedule,count,LowerFrames.choose] at hi ⊢ <;>
      split_ifs <;> decide
  rw [divisor,BitVec.toNat_ofNat]
  omega

theorem parent_num (hi : j < count l) :
    ((((w j >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000).truncate 32).zeroExtend 64 =
      addr (j/2) := by
  have small := hi.trans_le (count_le l)
  have eq : ((w j >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000 = addr (j/2) := by
    apply BitVec.eq_of_toNat_eq
    rw [addr_nat (by omega),BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
      bv_ofNat_toNat_of_lt (by omega),Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    change (j / 2 * 64 % 2^64 + 0x92000) % 2^64 = 0x92000 + 64*(j/2)
    rw [Nat.mod_eq_of_lt (show j/2 * 64 < 2^64 by omega),
      Nat.mod_eq_of_lt (show j/2 * 64 + 0x92000 < 2^64 by omega)]
    omega
  rw [eq]
  exact narrow (by rw [addr_nat (by omega),base]; omega)

theorem left_num (inner : j < count l/2) :
    (((w j <<< (7 : Nat)) + 0x92000).truncate 32).zeroExtend 64 = addr (2*j) := by
  have := count_le l
  have eq : (w j <<< (7 : Nat)) + 0x92000 = addr (2*j) := by
    apply BitVec.eq_of_toNat_eq
    rw [addr_nat (by omega),BitVec.toNat_add,BitVec.toNat_shiftLeft,
      bv_ofNat_toNat_of_lt (by omega),Nat.shiftLeft_eq]
    change (j * 128 % 2^64 + 0x92000) % 2^64 = 0x92000 + 64*(2*j)
    rw [Nat.mod_eq_of_lt (show j * 128 < 2^64 by omega),
      Nat.mod_eq_of_lt (show j * 128 + 0x92000 < 2^64 by omega)]
    omega
  rw [eq]
  exact narrow (by rw [addr_nat (by omega),base]; omega)

theorem triple_span (tip : count l/2 ≤ j) (hi : j < count l) :
    TopHash.Span (((72 * w (leafIndex l j) + 0x80000).truncate 32).zeroExtend 64) 72 := by
  have := leafIndex_lt tip hi
  have := count_le l
  have eq : (72 * w (leafIndex l j) + 0x80000).toNat =
      72 * leafIndex l j + 0x80000 := by
    rw [BitVec.toNat_add,BitVec.toNat_mul,bv_ofNat_toNat_of_lt (by omega)]
    change (72 * leafIndex l j % 2^64 + 0x80000) % 2^64 = _
    rw [Nat.mod_eq_of_lt (show 72 * leafIndex l j < 2^64 by omega),
      Nat.mod_eq_of_lt (show 72 * leafIndex l j + 0x80000 < 2^64 by omega)]
  rw [narrow (by rw [eq]; omega)]
  constructor <;> rw [eq] <;> (try unfold MEMORY_BYTES) <;> omega

#print axioms heads_num
#print axioms md_small
#print axioms parent_num
#print axioms left_num
#print axioms triple_span
end Alias29.U2752.LogHeap.Meter

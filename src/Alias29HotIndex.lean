import Alias29HotMath
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 500000

def indexN (q v raw : Nat) :=
  q/108098%29*10782720 + tableWord (v%5265) + raw/2^18%128 + raw/2^25%16*4992

theorem lut (s : MachineState) (ht : Table s) (v : Word) :
    ((s.getWord32 ((rv64_remu v 5265#64 <<< (2 : Nat)) + 16736256#64)).zeroExtend 64).toNat =
     tableWord (v.toNat%5265) := by
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
  have hr : (rv64_remu v 5265#64).toNat = v.toNat % 5265 := rfl
  have hi : v.toNat % 5265 < 5265 := Nat.mod_lt _ (by decide)
  rw [← ht _ hi]
  apply congrArg (fun a => (s.getWord32 a).toNat)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,hr,BitVec.toNat_ofNat]
  generalize v.toNat % 5265 = k at *
  rw [Nat.mod_eq_of_lt (show k*2^2 < 2^64 by omega)]
  rw [Nat.mul_comm, Nat.add_comm]
  rfl

theorem low7 (w : Word) :
    ((w >>> (18 : Nat)) &&& 127).toNat = w.toNat / 2^18 % 128 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 7
theorem low4 (w : Word) :
    ((w >>> (25 : Nat)) &&& 15).toNat = w.toNat / 2^25 % 16 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 4

theorem index_sum (i j k l : Nat) (hi : i < 29) (hj : j < 5265) (hk : k < 128) (hl : l < 16) :
    ((((i*10782720 % 2^64 + tableWord j) % 2^64 + k) % 2^64 + l*4992 % 2^64) % 2^64) =
      i*10782720 + tableWord j + k + l*4992 := by
  have h : tableWord j < 10782720 := by unfold tableWord;omega
  rw [Nat.mod_eq_of_lt (show i*10782720 < 2^64 by omega),
      Nat.mod_eq_of_lt (show l*4992 < 2^64 by omega),
      Nat.mod_eq_of_lt (show i*10782720+tableWord j < 2^64 by omega),
      Nat.mod_eq_of_lt (show i*10782720+tableWord j+k < 2^64 by omega),
      Nat.mod_eq_of_lt (show i*10782720+tableWord j+k+l*4992 < 2^64 by omega)]

theorem index_nat (s : MachineState) (ht : Table s) (q v raw : Word) :
    (index (rv64_remu (rv64_divu q 108098#64) 29 * 10782720#64)
      ((s.getWord32 ((rv64_remu v 5265#64 <<< (2 : Nat)) + 16736256#64)).zeroExtend 64)
      raw 4992#64).toNat = indexN q.toNat v.toNat raw.toNat := by
  unfold index
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul,
      low7,low4,lut s ht]
  exact index_sum (q.toNat/108098%29) (v.toNat%5265) (raw.toNat/2^18%128) (raw.toNat/2^25%16)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

theorem positioned_exact (s : MachineState) (hr : Ready s) (hc : Consts s) (ht : Table s)
    (q v raw : Word) :
    positioned s q v raw =
      hit s (BitVec.ofNat 64 (Alias29.point (indexN q.toNat v.toNat raw.toNat)).2.1)
        raw (BitVec.ofNat 64 (q.toNat % 108098)) := by
  obtain ⟨_,h1,h25,h26,h27⟩ := hr
  unfold positioned
  dsimp only
  rw [h1,h25,h26,h27,hc.2.2.2.2.2.2.2,zone_row,index_nat s ht]
  have eq : (rv64_remu q 108098#64).toNat = q.toNat % 108098 := rfl
  rw [←eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
#print axioms positioned_exact
end Alias29.Images.Hot

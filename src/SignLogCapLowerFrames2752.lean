import SignLogCapLowerTable2752
import SignLogCapLowerApart2752
import SignLowerTipIndex
import SignLogCapLowerSaveSite2752

namespace Alias29.U2752.LogHeap.Meter
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open Uniform2752.JoinLabel (divisor)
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
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open Uniform2752.JoinLabel (divisor)
open LowerFrames (leaf_index)
variable {l : Layer} {s : MachineState} {j : Nat}

structure FrameRead (l : Layer) (j n : Nat) (s : MachineState) : Prop where
  base : TopSeek.word s (addr j) 0 = lists l j
  finish : TopSeek.word s (addr j) 4 = record l j n
  limit : TopSeek.word s (addr j) 8 = heads l j
  md : TopSeek.word s (addr j) 12 = divisor (modulus l j)
  left : TopSeek.word s (addr j) 16 = if j < count l / 2 then addr (2*j) else 0
  par : TopSeek.word s (addr j) 20 = addr (j/2)
  triple : count l / 2 ≤ j → TopHash.Span (TopSeek.word s (addr j) 40) 72

structure Frames (l : Layer) (a : Account) (s : MachineState) : Prop where
  read : ∀ j, 1 ≤ j → j < count l → FrameRead l j (a.len j) s
  root : a.len 1 = 0

theorem frame_read (hi : j < count l) (f : Fields l j s) : FrameRead l j 0 s := by
  have rd := TopSeek.word_eq_getWord32 (frame_low hi).1.align s
  have fits := narrow (x := lists l j) (by have := (list_span hi.le).2.1; omega)
  have ends := narrow (x := heads l j) (by rw [heads_num hi]; have := past hi; omega)
  constructor
  · exact (rd 0).trans ((congrArg (BitVec.zeroExtend 64) f.start).trans fits)
  · rw [record,show LowerFrames.w (32*0) = 0#64 from rfl,BitVec.add_zero]
    exact (rd 4).trans ((congrArg (BitVec.zeroExtend 64) f.finish).trans fits)
  · exact (rd 8).trans ((congrArg (BitVec.zeroExtend 64) f.limit).trans ends)
  · exact (rd 12).trans ((congrArg (BitVec.zeroExtend 64) f.modulus).trans (narrow (md_small hi)))
  · refine (rd 16).trans ((congrArg (BitVec.zeroExtend 64) f.left).trans ?_)
    split
    next inner => exact left_num inner
    next => rfl
  · exact (rd 20).trans ((congrArg (BitVec.zeroExtend 64) f.parent).trans (parent_num hi))
  · intro tip
    have eq := (rd 40).trans (congrArg (BitVec.zeroExtend 64) (f.triple tip))
    rw [eq,leaf_index tip hi]
    exact triple_span tip hi

theorem frames_empty (read : ∀ j, 1 ≤ j → j < count l → Fields l j s) :
    Frames l Account.empty s := ⟨fun j lo hi => frame_read hi (read j lo hi),rfl⟩
end

end Alias29.U2752.LogHeap.Meter

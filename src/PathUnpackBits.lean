import PathMergeCode
import PathMemory2752

/-! The representation used by a two-child path merge. Combine n bits
from the signature and the bottom 129-n bits of a supplied digit. The
definition also covers arbitrary values of the digit on rejected paths. -/

namespace Alias29.U2752.PathUnpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PathMemory
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 800000

variable {z : Bytes 2752} {p n : Nat} {lo hi : Word}

def node (z : Bytes 2752) (p n : Nat) (c : Word) : BitVec 129 :=
  (z.extractLsb' p n).setWidth 129 ||| (c.setWidth 129 <<< n)

theorem bit (z : Bytes 2752) (p n : Nat) (c : Word) {i : Nat} (small : i < 129) :
    (node z p n c).getLsbD i =
      if i < n then z.getLsbD (p+i) else c.getLsbD (i-n) := by
  rw [node,BitVec.getLsbD_or,BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth]
  by_cases h : i < n
  · simp [small,h]
  · simp [small,h,show i-n < 129 by omega]

theorem lower (c : Word) (wide : 64 < n) (h : lo.extractLsb' 0 64 = z.extractLsb' p 64) :
    lo = (node z p n c).extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have eq := congrArg (fun w => w.getLsbD i) h
  rw [BitVec.getLsbD_extractLsb',bit _ _ _ _ (by omega)]
  simp [hi, show i < n by omega] at eq ⊢
  exact eq

theorem upper (c : Word) (wide : 64 < n) (narrow : n < 128)
    (h : hi.extractLsb' 0 (n-64) = z.extractLsb' (p+64) (n-64)) :
    (hi <<< (128-n) >>> (128-n)) ||| (c <<< (n-64)) = (node z p n c).extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i sub
  rw [BitVec.getLsbD_extractLsb',bit _ _ _ _ (by omega),BitVec.getLsbD_or,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_shiftLeft]
  by_cases before : i < n-64
  · have eq := congrArg (fun w => w.getLsbD i) h
    simp [sub,before,Nat.add_assoc] at eq
    simp [sub,show 128-n+i < 64 by omega,show 64+i < n by omega,
      before,eq]
  · simp [sub,show ¬128-n+i < 64 by omega,show ¬64+i < n by omega,
      before,show 64+i-n = i-(n-64) by omega]

theorem top (z : Bytes 2752) (p : Nat) (c : Word) (narrow : n < 128) :
    (c >>> (128-n)) &&& 1#64 = BitVec.ofNat 64 (PathMerge.high (node z p n c)) := by
  rw [PathMerge.high,bit _ _ _ _ (by decide),if_neg (show ¬128 < n by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight]
  cases i with
  | zero => cases h : c.getLsbD (128-n) <;> simp
  | succ i =>
    have h : (1#64).getLsbD (i+1) = false := by simp
    rw [h,Bool.and_false]
    split <;> simp

#print axioms lower
#print axioms upper
#print axioms top
end Alias29.U2752.PathUnpack

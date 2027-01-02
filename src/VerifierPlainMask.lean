import PairWriteCode

/-! A completed plain digit appends exactly one high bit. The mask
is clear beyond the completed prefix, including when the bit is zero. -/
namespace Alias29.U2752.Verifier.Plain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open PairWrite (Node high)
set_option autoImplicit false

def bit (mask : Word) (i : Nat) := mask.toNat / 2^i % 2
def insert (mask : Word) (i : Nat) (x : Node) :=
  mask ||| (BitVec.ofNat 64 (high x) <<< i)

theorem mask_insert {m : Word} {i : Nat} (hi : i < 64) (small : m.toNat < 2^i) (x : Node) :
    let n := insert m i x
    n.toNat < 2^(i+1) ∧ bit n i = high x ∧ ∀ j < i, bit n j = bit m j := by
  intro n
  have one : high x < 2 := by unfold high; split <;> decide
  have low : m.toNat + high x * 2^i < 2^(i+1) := by
    rw [Nat.pow_succ]
    unfold high
    split <;> omega
  have fit := low.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  have add := bv_or_shift_eq_add (b := high x) small hi.le (by omega)
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at add
  have eq : n.toNat = m.toNat + high x * 2^i := by
    rw [show n = _ from add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  refine ⟨eq.trans_lt low,?_,?_⟩
  · rw [bit,eq,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt small,Nat.zero_add,Nat.mod_eq_of_lt one]
  · intro j hj
    have keep : n.toNat % 2^i = m.toNat := by
      rw [eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small]
    have div : 2^j * 2 ∣ 2^i := by rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow _ hj
    rw [bit,bit,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,
      ← Nat.mod_mod_of_dvd n.toNat div,keep]

end Alias29.U2752.Verifier.Plain

import SignStoreRingLoop

/-! Both reduced child indices fit the next active width. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.RingMeta
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 12000
set_option maxHeartbeats 400000
variable {s : MachineState} {x y : Word} {n d : ℕ}

theorem shrink (lo : x.toNat < n) (hi : x.toNat < 4098) :
    (reduce x).toNat < n ∧ (reduce x).toNat < 2049 := by
  unfold reduce
  simp only [BitVec.ult,decide_eq_true_eq,show (2049#64).toNat = 2049 by rfl]
  split
  · omega
  · rw [BitVec.toNat_sub,show (2049#64).toNat = 2049 by rfl]
    omega

theorem branch_bound (lo : x.toNat < n) (hi : x.toNat < 2049) (y : Word) :
    (next x y).toNat < 2*n ∧ (next x y).toNat < 4098 ∧
    (next x y ^^^ 1).toNat < 2*n ∧ (next x y ^^^ 1).toNat < 4098 := by
  have one : y.toNat &&& 1 ≤ 1 := Nat.and_le_right
  simp only [next,BitVec.toNat_xor,BitVec.toNat_add,BitVec.toNat_shiftLeft,
    BitVec.toNat_and,Nat.shiftLeft_eq,show (1 : Word).toNat = 1 from rfl]
  rw [Nat.mod_eq_of_lt (show x.toNat*2^1 < 2^64 by omega),
    Nat.mod_eq_of_lt (show x.toNat*2^1+(y.toNat &&& 1) < 2^64 by omega)]
  rcases show y.toNat &&& 1 = 0 ∨ y.toNat &&& 1 = 1 by omega with h|h
  · rw [h,Nat.add_zero,Nat.xor_one_of_even (by simp)]
    omega
  · have flip : (x.toNat*2^1+1) ^^^ 1 = x.toNat*2^1 := by
      rw [← Nat.xor_one_of_even (show Even (x.toNat*2^1) by simp),Nat.xor_assoc,
        Nat.xor_self,Nat.xor_zero]
    rw [h,flip]
    omega

theorem position_bound (start : (s.getMem 4368).toNat < 2^d) (hd : d ≤ 6) (i : ℕ) :
    (position s i).toNat < 2^(d+i) ∧ (position s i).toNat < 2049 := by
  induction i with
  | zero =>
    have := Nat.pow_le_pow_right (n := 2) (by decide) hd
    exact ⟨start,by rw [position]; omega⟩
  | succ i ih =>
    obtain ⟨a,b,_⟩ := branch_bound ih.1 ih.2 (bits s i)
    rw [position,← Nat.add_assoc,pow_succ,Nat.mul_comm]
    exact shrink a b

def sibling (s : MachineState) (j : ℕ) :=
  reduce (next (position s j) (bits s j) ^^^ 1)

theorem sibling_bound (start : (s.getMem 4368).toNat < 2^d) (hd : d ≤ 6) (j : ℕ) :
    (sibling s j).toNat < 2^(d+j+1) ∧ (sibling s j).toNat < 2049 := by
  obtain ⟨lo,hi⟩ := position_bound start hd j
  obtain ⟨_,_,a,b⟩ := branch_bound lo hi (bits s j)
  rw [pow_succ,Nat.mul_comm]
  exact shrink a b

#print axioms shrink
#print axioms branch_bound
#print axioms position_bound
#print axioms sibling_bound
end Alias29.U2752.Signer.Scan.Stores.RingMeta

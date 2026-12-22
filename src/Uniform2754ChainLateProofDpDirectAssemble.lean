import Uniform2754ChainLateProofDpDirectScale
namespace Uniform2754.DirectKernel
open Finset Alias29.Radix
set_option maxHeartbeats 1800000

/-- Write in descending order, with the first entry at the most significant end. -/
def descending (bits : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (descending bits f n <<< bits) + f n

theorem descending_eq (bits : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    descending bits f n = ∑ j ∈ range n, f j * (2^bits)^(n-1-j) := by
  induction n with
  | zero => simp [descending]
  | succ n ih =>
    rw [descending, Nat.shiftLeft_eq, ih, sum_mul, sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self,pow_zero,mul_one]
    refine congrArg (· + f n) (sum_congr rfl fun j hj => ?_)
    have := mem_range.mp hj
    rw [mul_assoc,← pow_succ,show n-1-j+1=n-j by omega]

/-- The padding is implicit. Only nontrivial split positions are read. -/
def assemble (bits top D T : ℕ) (f : ℕ → ℕ → ℕ) :=
  descending (bits*(top+1)) (fun d =>
    ((D*T)^(top-d) * descending bits (f d) (d+1)) <<< (bits*(top-d))) (top+1)

theorem assemble_eq (bits top D T : ℕ) (f : ℕ → ℕ → ℕ)
    (pad : ∀ d ≤ top, ∀ e ≤ top, d < e → f d e = 0) :
    assemble bits top D T f = collect bits top D T f := by
  rw [assemble,descending_eq,collect,rowWords,pack,Fintype.sum_prod_type]
  have rectangle (m : ℕ) (g : ℕ → ℕ → ℕ) :
      (∑ d : Fin m, ∑ e : Fin m, g d.val e.val) =
      ∑ d ∈ range m, ∑ e ∈ range m, g d e := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun d _ => Fin.sum_univ_eq_sum_range (g d.val) m
  simp only [reverseSlot,groupIndex,scaled]
  rw [rectangle (top+1) (fun d e => (D*T)^(top-d)*f d e *
    (2^bits)^((top+1)*(top+1)-1-(d*(top+1)+e)))]
  refine sum_congr rfl fun d hd => ?_
  have h := mem_range.mp hd
  rw [descending_eq,Nat.shiftLeft_eq,mul_sum,sum_mul,sum_mul]
  refine Eq.trans ?_ (sum_subset (s₁ := range (d+1)) (range_mono (show d+1 ≤ top+1 by omega)) ?_)
  · refine sum_congr rfl fun e he => ?_
    have le := mem_range.mp he
    have ix : (d+1-1-e)+(top-d)+(top+1)*(top+1-1-d) =
        (top+1)*(top+1)-1-(d*(top+1)+e) := by
      have lt := Nat.mul_le_mul_right (top+1) (show d+1 ≤ top+1 by omega)
      rw [Nat.succ_mul] at lt
      rw [Nat.mul_comm (top+1) (top+1-1-d),Nat.sub_mul, Nat.sub_mul,one_mul]
      omega
    rw [pow_mul (2:ℕ) bits (top+1)]
    rw [pow_mul (2:ℕ) bits (top-d), ←pow_mul (2^bits), ←ix,pow_add,pow_add]
    ac_rfl
  intro e he hn
  rw [pad d (by omega) e (by simpa using he) (by simp only [mem_range] at hn;omega)]
  simp

#print axioms assemble_eq
end Uniform2754.DirectKernel

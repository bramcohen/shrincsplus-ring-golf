import Alias29ContactsPairKernelDot
import Alias29ContactsPairMatrix
namespace Alias29.PairLite
open Finset FastRows
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
variable (s m n : ℕ) (f : Matrix) (x : ℕ → ℕ)
theorem seriesAcc : acc x n = ∑ j ∈ range n,x j := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc,ih,sum_range_succ]
theorem leftAcc : backward s x n = ∑ j ∈ range n,x j*(2^s)^j := by
  induction n with
  | zero => simp [backward]
  | succ n ih => rw [backward,ih,sum_range_succ,Nat.shiftLeft_eq,pow_mul,add_comm]
theorem rightAcc : forward s x n = ∑ j ∈ range n,x j*(2^s)^(n-1-j) := by
  induction n with
  | zero => simp [forward]
  | succ n ih =>
    rw [forward,ih,sum_range_succ,Nat.shiftLeft_eq,sum_mul,add_comm,
      show n+1-1-n=0 by omega,pow_zero,mul_one]
    apply congrArg (· + x n)
    apply sum_congr rfl
    intro i h
    have := mem_range.mp h
    rw [mul_assoc,←pow_succ,show n-1-i+1=n+1-1-i by omega]
def rowsFin (f : Matrix) (i : Fin m) (j : Fin n) := f i.val j.val
def columnFin (x : ℕ → ℕ) (j : Fin n) := x j.val

theorem rowPack :
    rows s n f m = PairedMatrix.left (2^s) (rowsFin m n f) := by
  rw [rows,leftAcc,←Fin.sum_univ_eq_sum_range,PairedMatrix.left]
  apply sum_congr rfl
  intro i _
  rw [leftAcc,←Fin.sum_univ_eq_sum_range,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [rowsFin,pow_add,pow_mul 2 s n,mul_assoc,mul_comm ((2^s)^j.val),pow_mul]

theorem dotEq (i : ℕ) (h : i<m) :
    dot s m n f x i = ∑ j ∈ range n,f i j * x j := by
  rw [dot]
  split
  · rename_i p
    have b : (∑ a, ∑ j, rowsFin m n f a j) * (∑ j,columnFin n x j) < 2^s := by
      simp only [sumRows,seriesAcc,←Fin.sum_univ_eq_sum_range] at p
      exact p
    have y := PairedMatrix.gemv_eq (2^s) (rowsFin m n f) (columnFin n x) b ⟨i,h⟩
    rw [vec,rowPack,rightAcc,←Fin.sum_univ_eq_sum_range,Nat.shiftRight_eq_div_pow,pow_mul,
      ←Fin.sum_univ_eq_sum_range]
    exact y
  exact seriesAcc n _
#print axioms dotEq
end Alias29.PairLite

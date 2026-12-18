import Uniform2754ChainRepairPrecision
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Integers
open Paths _root_.Alias29 _root_.Alias29.CDF

def radixFee (s : ℕ) : ℕ := 2^directLag (s+4)
theorem feePos (s : ℕ) : 0<radixFee s := by unfold radixFee; positivity

def reuse (s a : ℕ) (X : ℕ → ℕ) (h : ℕ) :=
  FastRows.acc (fun i => FastEnd.comb a i * X (i+h) * radixFee s^(a-i)) (a+1)

theorem rentalEq (s : ℕ) : rental s=1/(radixFee s:ℚ) := by simp [rental,radixFee]

theorem reuseEq (s a k l u : ℕ) (X : Sheet) :
    reserves s a k l u (cash X) =
      norm (reuse s (a-k) (X k) (l+u))/(radixFee s:ℚ)^(a-k) := by
  rw [reserves,reuse,accFast,acc_eq,norm,Nat.cast_sum,sum_div,sum_div]
  refine sum_congr rfl fun i h => ?_
  have w := Nat.le_of_lt_succ (mem_range.mp h)
  have pos : (0:ℚ)<radixFee s := by exact_mod_cast feePos s
  have he : (radixFee s:ℚ)^(a-k)=(radixFee s:ℚ)^(a-k-i)*(radixFee s:ℚ)^i :=
    by rw [←pow_add,Nat.sub_add_cancel w]
  rw [rentalEq,div_pow,one_pow,combEq8,cash,norm,he,show l+i+u=i+(l+u) by omega]
  push_cast
  field_simp
  <;> ring

def shift (s a h : ℕ) (X : ℕ → ℕ) (j l : ℕ) :=
  h.descFactorial j * reuse s a X (l+(h-j))

theorem shiftEq (s N a k : ℕ) (X : Sheet) (j l : ℕ) :
    settleTail s N a k (cash X) j l =
      norm (shift s (a-k) (N-a) (X k) j l)/(radixFee s:ℚ)^(a-k) := by
  simp only [settleTail,reuseEq,shift,norm,Nat.cast_mul,mul_div_assoc]

theorem shiftEqual (s N a k : ℕ) (X : Sheet) (j l : ℕ) (h : k≤a) :
    settleTail s N a k (cash X) j l =
      norm (shift s (a-k) (N-a) (X k) j l * (radixFee s)^k)/(radixFee s:ℚ)^a := by
  have pos : (0:ℚ)<radixFee s := by exact_mod_cast feePos s
  have he : (radixFee s:ℚ)^a=(radixFee s:ℚ)^(a-k)*(radixFee s:ℚ)^k :=
    by rw [←pow_add,Nat.sub_add_cancel h]
  rw [shiftEq,norm,norm,Nat.cast_mul,Nat.cast_pow,he,mul_div_right_comm,
    mul_div_mul_right _ _ (by positivity)]
#print axioms shiftEqual

end Integers
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


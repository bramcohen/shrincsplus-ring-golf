import Uniform2754IncompleteD1QuietTail

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

/-- Closing a nonfinal first block charges the same masks for every strict thinning. -/
def jumpRate (k b x n i : ℕ) :=
  let v := quietBit 3 k b i
  priceAmount 0 (16 * extendCode x n v k)

def jumpLeaf (B k b x n : ℕ) :=
  ((1+B)^k - B^k) * priceAmount 0 (16 * extendCode x n b k) +
    B^k * jumpRate k b x n k

theorem jumpRateStrict {k i : ℕ} (hi : i < k) (b x n : ℕ) :
    jumpRate k b x n i = priceAmount 0 (16 * extendCode x n b k) := by
  simp [jumpRate,quietBit,hi.ne]

theorem jumpLeafEq (B k b x n : ℕ) :
    jumpLeaf B k b x n =
      ∑ i ∈ range (k+1), k.choose i * jumpRate k b x n i * B^i := by
  have bin : (1+B)^k = ∑ i ∈ range (k+1), k.choose i * B^i := by
    rw [Nat.add_comm,add_pow]
    apply sum_congr rfl
    intro i _
    simp [mul_comm]
  rw [sum_range_succ] at bin
  simp only [Nat.choose_self,one_mul] at bin
  rw [jumpLeaf,bin,Nat.add_sub_cancel,sum_mul,sum_range_succ,Nat.choose_self,one_mul,
    mul_comm (B^k)]
  apply congrArg (· + _)
  apply sum_congr rfl
  intro i hi
  rw [jumpRateStrict (mem_range.mp hi),mul_right_comm]

#print axioms jumpLeafEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

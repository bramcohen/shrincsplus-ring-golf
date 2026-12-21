import Uniform2754IncompleteD1QuietCode
import Uniform2754IncompleteD1RankAmount
import Uniform2754IncompleteD1ClassFold

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (foldNat foldNatSum)
set_option Elab.async false

def fastBinomial (k : ℕ) (f : ℕ → ℕ) :=
  foldNat (fun i => k.descFactorial i / i.factorial * f i) (k+1)

theorem fastBinomialEq (k : ℕ) (f : ℕ → ℕ) :
    fastBinomial k f = ∑ i ∈ range (k+1), k.choose i * f i := by
  rw [fastBinomial,foldNatSum]
  apply sum_congr rfl
  intro i _
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

def quietQuote (t k b x n : ℕ) :=
  priceAmount 0 (16 * extendCode x n (quietBit t k b k) k + 2^t)

def quietTail : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,t,k,b,x,n => quietQuote t k b x n * 2^(28-k)
  | d+1,t,k,b,x,n =>
    if k = 0 then 0 else
    fastBinomial k (fun i => quietTail d (t+1) i (quietBit t k b i)
      (extendCode x n b (k-i)) (nextLen n b (k-i))) * 2^(28-k)

def quietExponent (d : ℕ) := (d+1)*28 + 48

theorem quietExponentSucc (d : ℕ) : quietExponent (d+1) = quietExponent d + 28 := by
  unfold quietExponent
  omega

#print axioms fastBinomialEq
#print axioms quietExponentSucc
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

import Uniform2754ChainOrderedProofNativeContractSheet
import Alias29ContactsPairKernelVectorEq
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
open Contacts Paths Finset Batch Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
open _root_.Alias29.PairLite (leftAcc rightAcc forward backward seriesAcc)

def gather (R h d : ℕ) (w : ℕ → ℕ) (v : ℕ → ℕ → ℕ) :=
  weighted d w (fun e => encode R h (v e))

theorem gatherEq (R h d : ℕ) (w : ℕ → ℕ) (v : ℕ → ℕ → ℕ) :
    gather R h d w v=encode R h (fun s => weighted d w (fun e => v e s)) := by
  simp only [gather,weightedEq,encode,mul_sum,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc]

/-- Use a single split sum packed by outgoing count, then one product with
the reversed invoice column. The guard tests all coefficients together. -/
def cross (b h d : ℕ) (w : ℕ → ℕ) (v : ℕ → ℕ → ℕ) (y : ℕ → ℕ)
    (A B Y Z : ℕ) :=
  if A*Y<2^b then ((B*Z) >>> (b*(h-1)))%(2^b)
  else ∑ s∈range h, weighted d w (fun e => v e s)*y s

theorem crossEq (b h d : ℕ) (w : ℕ → ℕ) (v : ℕ → ℕ → ℕ) (y : ℕ → ℕ) :
    cross b h d w v y (gather 1 h d w v) (gather (2^b) h d w v)
      (_root_.Alias29.FastRows.acc y h) (forward b y h) =
      ∑ e∈range (d+1), w e* ∑ s∈range h, v e s*y s := by
  let f := fun (_ s : ℕ) => weighted d w (fun e => v e s)
  have key : _root_.Alias29.PairLite.dot b 1 h f y 0 =
      ∑ e∈range (d+1), w e* ∑ s∈range h, v e s*y s := by
    rw [_root_.Alias29.PairLite.dotEq b 1 h f y 0 (by decide)]
    simp only [f,weightedEq,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  have h1 : _root_.Alias29.PairLite.sumRows 1 h f = gather 1 h d w v := by
    simp [_root_.Alias29.PairLite.sumRows,seriesAcc,f,gatherEq,encode]
  have h2 : _root_.Alias29.PairLite.rows b h f 1 = gather (2^b) h d w v := by
    simp [_root_.Alias29.PairLite.rows,leftAcc,f,gatherEq,encode]
  rw [←key]
  simp only [_root_.Alias29.PairLite.dot,h1,_root_.Alias29.PairLite.vec,h2,cross,
    Nat.mul_zero,zero_add,seriesAcc,f]

#print axioms crossEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract

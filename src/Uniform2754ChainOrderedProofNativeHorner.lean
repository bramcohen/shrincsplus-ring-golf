import Uniform2754ChainOrderedProofNativeFused
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.Packed
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def seq (R : ℕ) (T : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => seq R T k * R + T k

theorem seqEval (R : ℕ) (T : ℕ → ℕ) (k n : ℕ) (h : k≤n+1) :
    seq R T k * R^(n+1-k) = ∑ a∈range k,T a * R^(n-a) := by
  induction k with
  | zero => simp [seq]
  | succ k ih =>
    rw [seq,add_mul,mul_assoc,←pow_succ',show n+1-(k+1)+1=n+1-k by omega,
      ih (by omega),sum_range_succ,show n+1-(k+1)=n-k by omega]

def rows (R : ℕ) (T : ℕ → ℕ) (k n : ℕ) :=
  seq R T k * R^(n+1-k)

def board (n m B : ℕ) (T : ℕ → ℕ → ℕ) :=
  rows (B^((n+1)*(n+1))) (fun a => rows (B^(n+1)) (T a) (n-m-a+1) n)
    (n-m+1) n * B^n

theorem boardEq (n m B : ℕ) (T : ℕ → ℕ → ℕ) : board n m B T=packedEnd n m B T := by
  unfold board rows packedEnd
  rw [seqEval _ _ _ _ (by omega),sum_mul]
  apply sum_congr rfl
  intro a _
  rw [seqEval _ _ _ _ (by omega),sum_mul,sum_mul]
  apply sum_congr rfl
  intro b _
  rw [mul_assoc,mul_assoc,←pow_mul,←pow_mul,←pow_add,←pow_add]
  congr 2
  unfold ix
  simp only [add_zero,tsub_zero]
  ring

def assemble (n : ℕ) (M : Finset ℕ) (T : ℕ → ℕ → ℕ → ℕ) (B : ℕ) :=
  ∑ m∈M, board n m B (T m) * B^(n-m)

theorem assembleEq (n : ℕ) (M : Finset ℕ) (T : ℕ → ℕ → ℕ → ℕ) :
    assemble n M T = pool n M T := by
  funext B
  simp only [assemble,pool,boardEq]

#print axioms assembleEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.Packed

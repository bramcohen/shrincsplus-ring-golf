import Uniform2754ChainOrderedProofNativeInvoices
import Uniform2754ChainOrderedProofNativePolynomial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.Packed
open Finset Polynomial _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000


def pool (n : ℕ) (M : Finset ℕ) (T : ℕ → ℕ → ℕ → ℕ) (B : ℕ) :=
  ∑ m∈M, packedEnd n m B (T m) * B^(n-m)

def fused (n : ℕ) (M : Finset ℕ) (T : ℕ → ℕ → ℕ → ℕ) (L : List Tick) :=
  ∑ m∈M, series n m (T m) L * Polynomial.X^(n-m)

theorem fusedCoeff {n : ℕ} {M : Finset ℕ} (T : ℕ → ℕ → ℕ → ℕ) (L : List Tick)
    (hm : ∀ m∈M,m≤n) (len : L.length≤n) :
    (fused n M T L).coeff (ix n n 0 0 0) = ∑ m∈M, tickRun (T m) L m 0 0 := by
  rw [fused,finsetSum_coeff]
  refine sum_congr rfl fun m h => ?_
  have q := hm m h
  have z : ix n n 0 0 0 = ix n m 0 0 0 + (n-m) := by unfold ix;omega
  rw [z,coeff_mul_X_pow,seriesAt _ _ q (by simpa using len)]
  simp

theorem foldLinear (n B : ℕ) (L : List Tick) (x : ℕ) :
    L.foldr (advance n B) x = L.foldr (advance n B) 1 * x := by
  induction L with
  | nil => simp
  | cons t L ih => rw [List.foldr_cons,List.foldr_cons,ih];unfold advance;ring

theorem evalFused (n B : ℕ) (M : Finset ℕ) (T : ℕ → ℕ → ℕ → ℕ) (L : List Tick) :
    (fused n M T L).eval B = L.foldr (advance n B) (pool n M T B) := by
  rw [fused,eval_finsetSum,foldLinear n B L (pool ..),pool,mul_sum]
  refine sum_congr rfl fun m h => ?_
  rw [eval_mul,eval_pow,eval_X,evalSeries,foldLinear n B L (packedEnd ..),mul_assoc]

theorem fusedQuick {n W : ℕ} {M : Finset ℕ} (T : ℕ → ℕ → ℕ → ℕ) (L : List Tick)
    (hm : ∀ m∈M,m≤n) (len : L.length≤n)
    (cap : L.foldr (advance n 1) (pool n M T 1)<2^W) :
    quick n n W L (pool n M T (2^W)) = ∑ m∈M, tickRun (T m) L m 0 0 := by
  rw [quick,sparseEq,Nat.shiftRight_eq_div_pow,pow_mul]
  rw [←evalFused] at cap ⊢
  rw [recover _ _ _ cap,fusedCoeff T L hm len]

def price (v : ℕ) (p : Fin 44) (m c r : ℕ) :=
  ⌈(v:ℚ)*coefficient p m c r⌉₊

theorem poolQuote {n W u v s : ℕ} {M : Finset ℕ} {p : Fin 44} {k : Fin 3}
    (tag : Paired.Status → Group) (L : List Group) (A : List Tick)
    (hm : ∀ m∈M,m≤n) (len : A.length≤n)
    (h : ∀ m∈M, List.Forall₂ Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Below
      (L.map (tick u ∘ ceilingRates k p.val s m tag)) A)
    (cap : A.foldr (advance n 1) (pool n M (price v p) 1)<2^W) :
    (↑(v*u^L.length):ℚ) * (∑ m∈M, amount k p s m tag L) ≤
      (quick n n W A (pool n M (price v p) (2^W)) : ℚ) := by
  rw [fusedQuick _ _ hm len cap,mul_sum,Nat.cast_sum]
  refine sum_le_sum fun m em => (chargeLe u v k p s m tag L).trans ?_
  exact Nat.cast_le.mpr (Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.ticksLE _ (h m em) m 0 0)
#print axioms poolQuote

#print axioms fusedQuick
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.Packed

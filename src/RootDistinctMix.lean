import RootDistinctPair
namespace Short2755.Primary.RootGame.Distinct
open Windows RateAudit Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
noncomputable section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]

def lower : ℚ := 9988/10000
def upper : ℚ := 10006/10000

theorem mixture (ν : Law K) (m : K → ℚ) (base : ℚ)
    (range : ∀ k, lower*base ≤ m k ∧ m k ≤ upper*base) :
    ν.ev (fun k => amp * (m k)^2) ≤ (1+1/10^6)*(ν.ev m)^2 := by
  have a := ν.affine (fun k => amp * (m k)^2) m (-amp*lower*upper*base^2)
    (amp*(lower+upper)*base) (fun k => by
    linarith only [mul_nonneg (by decide +kernel : 0 ≤ amp)
      (mul_nonneg (sub_nonneg.mpr (range k).1) (sub_nonneg.mpr (range k).2))])
  apply a.trans
  have b := sq_nonneg (lower*upper*base - (lower+upper)/2 * ν.ev m)
  unfold lower upper amp at *
  linarith only [b,sq_nonneg (ν.ev m)]

def total (n : ℕ) (p : K → J → ℚ) (f : K → J → ℕ → ℚ) (k : K) :=
  ∑ j, single (p k j) (f k j) n 0

theorem pool (μ : Law I) (ν : Law K) (v : J → I → ℚ) (n : ℕ)
    (p : K → J → ℚ) (f : K → J → ℕ → ℚ)
    (hp : ∀ k j, Safe (p k j)) (hf : ∀ k j, Good (f k j))
    (marginal : μ.ev (sumAt v) = ν.ev (total n p f))
    (binary : ∀ j l, j ≠ l → μ.ev (fun i => v j i * v l i) ≤
      ν.ev (fun k => joint (p k j) (p k l) (f k j) (f k l) n 0 0))
    (base : ℚ)
    (range : ∀ k, lower*base ≤ total n p f k ∧ total n p f k ≤ upper*base) :
    pairs μ v ≤ (1+1/10^6)*(μ.ev (sumAt v))^2 := by
  rw [marginal]
  apply le_trans _ (mixture ν _ base range)
  unfold total pairs
  simp only [sq,sum_mul,mul_sum,interchange]
  rw [sum_comm]
  refine sum_le_sum fun j _ => sum_le_sum fun l _ => ?_
  split
  · exact sum_nonneg fun k _ => mul_nonneg (ν.pos k) (mul_nonneg
      (by decide +kernel : 0 ≤ amp) (mul_nonneg (pos (hp k l) (hf k l) _ _)
      (pos (hp k j) (hf k j) _ _)))
  · next h =>
      exact (binary l j h).trans (mono ν fun k => pair (hp k l) (hp k j) (hf k l) (hf k j) n)
#print axioms pool
end
end Short2755.Primary.RootGame.Distinct

import SourceSleepIndex2752

/-! SourceLean2752.md, A single central coefficient for the entire Walk tariff. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
open Finset Polynomial
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open RetainPacked2752.Products
open RetainPacked2752 (descend)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
noncomputable section

def ticketPoly (D a : ℕ) (B : Tickets) (v : ℕ) :=
  ∑ i ∈ range (a+1), seriesTo (D+i) (B v i) * (C (descend a i) * stepWord 8^(a-i))

def rankPoly (N on : ℕ) (P T : Prices) (v : ℕ) :=
  ∑ j ∈ range (on+1), C (P v j * 2048^j) * stepWord 8^(on-j) * reverseRow N (T j)

def tariffPoly (D a on L masks : ℕ) (B : Tickets) (P T : Prices) (z : ℕ) :=
  let N := D+a+L+on
  (∑ v ∈ range masks, ticketPoly D a B v * rankPoly N on P T v) *
    (stepWord 1^(L-z) * stepWord 8^z)

theorem tariffTerm (N L z a i on j y u v w : ℕ) (f : ℕ → ℕ)
    (hz : z ≤ L) (hy : y+(L+(a-i)+(on-j)) ≤ N) :
    (C v * X^y * (C u * stepWord 8^(a-i)) *
      (C w * stepWord 8^(on-j) * reverseRow N f) *
      (stepWord 1^(L-z) * stepWord 8^z)).coeff N =
      u * (v * (w * sleepy f (L+(a-i)+(on-j)) (z+(a-i)+(on-j)) y)) := by
  let n := L+(a-i)+(on-j)
  let k := z+(a-i)+(on-j)
  have hk : k ≤ n := by unfold k n; omega
  have he : n-k = L-z := by unfold n k; omega
  have h : y ≤ N := by omega
  rw [show C v * X^y * (C u * stepWord 8^(a-i)) *
        (C w * stepWord 8^(on-j) * reverseRow N f) *
        (stepWord 1^(L-z) * stepWord 8^z) =
        C u * (C v * (C w *
          ((stepWord 1^(n-k) * stepWord 8^k * reverseRow N f) * X^y))) by
          rw [he]; unfold k; simp only [pow_add]; ring,
      coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow', if_pos h,
      sleepIndex N f n k y hk hy]

theorem tariffIndex (D a on L masks : ℕ) (B : Tickets) (P T : Prices)
    (z : ℕ) (hz : z ≤ L) :
    (tariffPoly D a on L masks B P T z).coeff (D+a+L+on) =
      tariffNum D a on L masks B P T z := by
  rw [tariffNum_eq _ _ _ _ _ _ _ _ _ hz]
  simp only [tariffPoly, ticketPoly, rankPoly, seriesTo, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul, finsetSum_coeff]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hi hy hj
  exact tariffTerm _ _ _ _ _ _ _ _ _ _ _ _ hz (by omega)

#print axioms tariffTerm
#print axioms tariffIndex
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots

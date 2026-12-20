import Uniform2754LateWeightedCharges
import Uniform2754LateWeightedDyadic

/-! Express the endpoint marker review as a linear combination of
unrounded moments, in ticks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

open _root_.Uniform2754.EndColumn Finset
open _root_.Uniform2754.EndCovers (coeff)
open _root_.Uniform2754.EndMarker (markDouble)
open OrbitLimits.Suffix.AnyCut.Forest.Physical.Link
namespace Endpoint

def pairs (n : ℕ) := range 3 ×ˢ range (n+1)

def copies (sz : ℕ) (i : ℕ × ℕ) :=
  if min 11 (i.1+i.2) = sz then coeff i.1 i.2 * markDouble i.1 i.2 else 0

def units (n sz : ℕ) (i : ℕ × ℕ) :=
  copies sz i * 1024^(2-i.1) * 2048^(n-i.2) * i.2.factorial

def price (sz : ℕ) (x : ℚ) (i : ℕ × ℕ) :=
  x * copies sz i / 1024^i.1 / 2

def factor (T : ℚ) (n j : ℕ) := 2^20 * T * (2*n/2^min 11 (45-j))

theorem as_sum (T : ℚ) (n j sz : ℕ) (M : ℕ → ℚ) :
    2^20 * reviewProjected T (fun d => M d / 2) n j sz =
      ∑ i ∈ pairs n, price sz (factor T n j) i * M i.2 := by
  rw [reviewProjected,pairs,sum_product]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  simp only [price,copies,factor,_root_.Uniform2754.EndCoverWired.genCount_eq_coeff]
  split <;> simp only [Nat.cast_mul,Nat.cast_zero] <;> ring

theorem coeff_eq (k : Fin 3) (n j sz : ℕ) (x : ℚ) (hg : degreeScale k.val (j+1) = 1)
    (i : ℕ × ℕ) (hi : i ∈ pairs n) :
    price sz x i * 2 * (degreeScale k.val (j+1) / 2048)^i.2 * (i.2.factorial:ℚ) =
      x / (1024^2 * 2048^n) * units n sz i := by
  simp only [pairs,mem_product,mem_range] at hi
  rw [price,div_mul_cancel₀ _ (by norm_num : (2:ℚ) ≠ 0),hg,units]
  exact scale_term x _ _ _ _ (by omega) (by omega)

#print axioms as_sum
#print axioms coeff_eq
end Endpoint
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

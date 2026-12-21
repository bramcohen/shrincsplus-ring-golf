import Uniform2754OrderedExtraMean
namespace Uniform2754.PriceBridge.OrderedReserve.Conditional
open Finset
variable {g lag : ℕ}

def prefixBill (P : ℕ → ℚ) (n : ℕ) := ∑ d∈range n,P d / (2:ℚ)^(d+1)

def stoppedBill (P : ℕ → ℚ) (g : ℕ) :=
  ∑ d∈range (g+1),P d / (2:ℚ)^min g (d+1)

theorem stoppedSplit (P : ℕ → ℚ) (le : lag ≤ g) :
    stoppedBill P g = prefixBill P lag +
      stoppedBill (fun d => P (lag+d)) (g-lag) / 2^lag := by
  unfold stoppedBill prefixBill
  rw [show g+1=lag+(g-lag+1) by omega,sum_range_add,sum_div]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [min_eq_right (by omega)]
  apply sum_congr rfl
  intro i _
  rw [show min g (lag+i+1) = min (g-lag) (i+1)+lag by omega,pow_add]
  ring

theorem stoppedQuote (P early : ℕ → ℚ) (R : ℚ)
    (first : ∀ d < min g lag,P d ≤ early d)
    (tail : lag ≤ g → stoppedBill (fun d => P (lag+d)) (g-lag) ≤ R)
    (last : g < lag → P g ≤ R) :
    stoppedBill P g ≤ prefixBill early (min g lag) + R / 2^min g lag := by
  have bound : prefixBill P (min g lag) ≤ prefixBill early (min g lag) :=
    sum_le_sum fun i hi => div_le_div_of_nonneg_right (first i (mem_range.mp hi)) (by positivity)
  rw [stoppedSplit P (min_le_left g lag)]
  refine add_le_add bound (div_le_div_of_nonneg_right ?_ (by positivity))
  rcases le_or_gt lag g with le|lt
  · rw [min_eq_right le]
    exact tail le
  rw [min_eq_left lt.le,Nat.sub_self]
  simpa [stoppedBill] using last lt
#print axioms stoppedQuote
end Uniform2754.PriceBridge.OrderedReserve.Conditional

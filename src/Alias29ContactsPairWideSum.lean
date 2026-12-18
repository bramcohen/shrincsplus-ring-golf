import Alias29ContactsPairWeight
import Alias29ContactsPairWideCoeff
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 11800

variable (u b q k : ℕ) (i j : Bool) (B : ℕ → Bill) (cut : ℕ)
def mixedHead (d : ℕ) :=
  ∑ e ∈ range (d+1), d.choose e *
    rowsOf u b q (origin k) i j (lanes e (d-e)) (B d) (decide (cut≤k+d))
def mixedSum (n : ℕ) (P : ℕ → ℕ) (d : ℕ) :=
  unpack (wideBase n) (wideBlock n (wideBase n) 0) d * P d

theorem mixedBound (d : ℕ) (v : d≤q-k) (h : orderedBill (B d)) :
    rowHead u b q (wideBase (q-k)) (wideCode q (q-k)) (origin k) i j B cut d ≤
      wideCount (q-k) d * mixedHead u b q k i j B cut d := by
  rw [rowHead,mixedHead,mul_sum]
  apply sum_le_sum
  intro e he
  rw [wideUnpack q (q-k) (by omega) d e v (Nat.le_of_lt_succ (mem_range.mp he)),mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (channelUpper _ _ _ _ _ _ _ _ _ h))

theorem mixedRow (h : k≤q) (o : ∀ d, orderedBill (B d)) (P : ℕ → ℕ)
    (y : ∀ d, d≤q-k → mixedHead u b q k i j B cut d ≤ P d * costUnit b (k+d))
    (C : ℕ)
    (p : paySum (q-k) 2048 (mixedSum (q-k) P) ≤ C * 2048^(q-k)) :
    fusedRow u b q 2048 (wideBase (q-k)) (wideCode q (q-k)) (origin k) i j B cut ≤
      C * fusedDen b q 2048 := by
  refine aggregateRow _ _ _ _ _ _ _ _ _ _ _ (by simpa [origin] using h) _ _ ?_ p
  intro d hd
  apply (mixedBound u b q k i j B cut d hd (o d)).trans
  rw [mixedSum,wideSimple (q-k) _ hd,mul_assoc]
  exact Nat.mul_le_mul_left _ (y d hd)
#print axioms mixedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

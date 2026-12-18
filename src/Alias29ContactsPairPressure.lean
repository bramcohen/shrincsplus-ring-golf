import Alias29ContactsPairWeight
import Alias29ContactsPairSupply
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11800

variable (u b q R : ℕ) (w : Window) (i j : Bool) (B : ℕ → Bill) (cut : ℕ)
def crowded (D : ℕ) (L : ℕ → ℕ → ℕ) (U : ℕ → ℕ) (d : ℕ) :=
  if d<D then
    ∑ e ∈ range (d+1), unpack R (integerBlock w u b q (R^(D+1)) (R^D)) (D*d+e) * L d e
  else unpack R (integerBlock w u b q R R) d * U d

theorem crowdedStep (D : ℕ) (L : ℕ → ℕ → ℕ) (U : ℕ → ℕ)
    (v : validState w q) (z : capBase w u b q ≤ R)
    (d : ℕ) (h : d≤q)
    (y : ∀ e, e≤d → quoteAt u b q w i j B cut d e ≤ if d<D then L d e else U d) :
    quoteStep u b q (capBase w u b q) (capCode w u b q) w i j B cut d ≤
      crowded u b q R w D L U d := by
  unfold crowded quoteStep
  split
  · rename_i hd
    apply sum_le_sum
    intro e he
    have a := Nat.le_of_lt_succ (mem_range.mp he)
    rw [supplyLow w u b q R v z h a hd]
    exact Nat.mul_le_mul_left _ (by simpa only [if_pos hd] using y e a)
  rename_i hd
  rw [←supplyDiag w u b q R v z h,sum_mul]
  exact sum_le_sum fun e he => Nat.mul_le_mul_left _ (by
    simpa only [if_neg hd] using y e (Nat.le_of_lt_succ (mem_range.mp he)))

theorem crowdedRow (D : ℕ) (L : ℕ → ℕ → ℕ) (U : ℕ → ℕ)
    (v : validState w q) (z : capBase w u b q ≤ R) (o : ∀ d, orderedBill (B d))
    (y : ∀ d, d≤q-w.k-w.x → ∀ e, e≤d →
      quoteAt u b q w i j B cut d e ≤ if d<D then L d e else U d)
    (C : ℕ)
    (p : paySum (q-w.k-w.x) (den u b) (crowded u b q R w D L U) ≤ C * (den u b)^(q-w.k-w.x)) :
    fusedRow u b q (den u b) (capBase w u b q) (capCode w u b q) w i j B cut ≤
      C * fusedDen b q (den u b) := by
  have h := v.2.2.2
  apply weightedRow _ _ _ _ _ _ _ _ _ _ _ (by omega) o
  apply le_trans _ p
  apply sum_le_sum
  intro d hd
  have a := Nat.le_of_lt_succ (mem_range.mp hd)
  exact Nat.mul_le_mul_right _ (crowdedStep u b q R w i j B cut D L U v z d (by omega) (y d a))
#print axioms crowdedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

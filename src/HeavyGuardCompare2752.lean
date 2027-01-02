import HeavyGuardFixed2752
import HeavyGuardOrders2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower
open Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks

variable {L T : Type} [Fintype L]

def guardedMass (s : Finset T) (a : T → L → End) (b : T → End) (w : T → ℚ) :=
  ∑ t ∈ s, if Guard (a t) (b t) then w t else 0

theorem compare (s : Finset T) (a : T → L → End) (b : T → End) (w : T → ℚ)
    (p : T → Charge L) (x : Site) (K : ℚ) (c r : ℕ)
    (pos : ∀ t ∈ s, ∀ n d g, 0 ≤ p t n d g)
    (pay : ∀ t ∈ s, ∀ n d g, useful (a t) (b t) g d → w t ≤ p t n d g)
    (rates : ∀ n d, (∑ t ∈ s, ∑ g, p t n d g) ≤ fixedRate x K c r d)
    (nn : 0 ≤ K) (free : guardedMass s a b w ≤ K) :
    guardedMass s a b w ≤ K * clip c r := by
  apply bounded nn free
  refine le_trans (sum_le_sum fun t ht => weighted (a t) (b t) (p t) (w t)
    (pos t ht) (pay t ht)) ?_
  rw [sum_comm,total,mul_sum]
  refine sum_le_sum fun n _ => ?_
  unfold orderCost
  rw [← sum_div,sum_comm,← fixedRate_sum x]
  exact div_le_div_of_nonneg_right (sum_le_sum fun d _ => rates n d) (by positivity)

#print axioms compare
end GuardPower
end
end Uniform2752.Heavy.Middle

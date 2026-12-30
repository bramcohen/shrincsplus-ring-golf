import HeavyMarkerIndex2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (s : Source q) (k : Fin 3) (j e : ℕ) (b : Bool) (l : Timeline)
  (D : Finset (List Arc)) (n c : List Arc → ℕ)
  (N : Fin 5) (d : Fin N.val → ↥shifts) (x : Core k)
variable (S : Finset (Fin q))

theorem restricted_le (h : Selected s k j e b D n c) :
    restricted k x (billAt k s j e b l N d x) S ≤
      ∑ u ∈ indexSet k l D n N x S, priceAt s k j l c N d x S u := by
  rw [restricted,indexSet,sum_product]
  refine sum_le_sum fun a _ => ?_
  rw [billAt,due,mul_sum,sum_product]
  refine sum_le_sum fun g _ => ?_
  refine (mul_le_mul_of_nonneg_left (term_bound s k j e b l D n c N d x h a g)
    (prod_nonneg fun i _ => by unfold μ; positivity)).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun z _ => (mul_assoc ..).symm

theorem residual_nn (u : Index k l N q) : 0 ≤ residual s k j l N d x u := by
  unfold residual avg
  refine div_nonneg (sum_nonneg fun _ _ => ?_) (by positivity)
  split <;> norm_num

theorem exists_trial (u : Index k l N q) (pos : 0 < priceAt s k j l c N d x S u) :
    ∃ p, validAt s k j l N d x u p := by
  by_contra! bad
  simp only [priceAt,residual,avg,bad,if_false,sum_const_zero,zero_div,mul_zero,lt_self_iff_false] at pos

def liveSet :=
  (indexSet k l D n N x S).filter fun u => 0 < priceAt s k j l c N d x S u

theorem live_bound (h : Selected s k j e b D n c) :
    restricted k x (billAt k s j e b l N d x) S ≤
      ∑ u ∈ liveSet s k j l D n c N d x S, priceAt s k j l c N d x S u := by
  refine (restricted_le s k j e b l D n c N d x S h).trans ?_
  rw [liveSet,sum_filter]
  refine sum_le_sum fun u _ => ?_
  split
  · exact le_rfl
  exact le_of_not_gt (by assumption)

end MarkerTerms

#print axioms MarkerTerms.restricted_le
#print axioms MarkerTerms.residual_nn
#print axioms MarkerTerms.exists_trial
#print axioms MarkerTerms.live_bound
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook

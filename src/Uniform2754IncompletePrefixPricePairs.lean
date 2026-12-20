import Uniform2754IncompletePrefixReducedTotal
import Uniform2754IncompletePrefixTrailBonus
import Uniform2754IncompletePrefixSubsetProducts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout

def unitFee (m : ℕ) (p : ℚ) (f : Spot → ℚ) (z : Spot) :=
  if m ≤ z.1 then basic p z * f z else 0

theorem unitNN (m : ℕ) {p : ℚ} (hp : 0 ≤ p) {f : Spot → ℚ}
    (hf : ∀ z, 1 ≤ f z) (z : Spot) : 0 ≤ unitFee m p f z := by
  unfold unitFee
  split
  · exact mul_nonneg (basicNN hp z) (zero_le_one.trans (hf z))
  exact le_rfl

theorem pricePairs (m q : ℕ) (w : Outline → ℚ) {p : ℚ} (hp : 0 ≤ p)
    (y : ℤ) (f : Spot → ℚ) (hf : ∀ z, 1 ≤ f z)
    (bound : ∀ o, o.start = y → w o ≤
      (1/2:ℚ)^o.pattern.bits * p^o.pattern.degree * trailCost f (finalSpots o))
    (u v : List Spot) (nd : (u++v).Nodup) :
    billPairs m q w y (u,v) ≤
      trailCost (unitFee m p f) u * trailCost (unitFee m p f) v := by
  let l := u++v
  let S := permitted q y (u,v)
  rw [trailCost,trailCost,←List.prod_append,←List.map_append]
  change (∑ s ∈ S, activePrice m w (built y (u,v) s)) ≤ trailCost (unitFee m p f) l
  by_cases age : ∀ z ∈ l, m ≤ z.1
  · have sub (s) (hs : s ∈ S) : s ⊆ l.toFinset := by
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_filter.mp (mem_filter.mp hs).1).1
      exact (mem_powersetCard.mp hi).1.trans (filter_subset _ _)
    have clip (s) (hs : s ∈ S) : clipped l s := (mem_filter.mp hs).2.1
    have nn := trailNN f (fun z => zero_le_one.trans (hf z)) l
    have fee : trailCost (unitFee m p f) l =
        (∏ z ∈ l.toFinset, basic p z) * trailCost f l := by
      unfold trailCost
      rw [←List.prod_toFinset _ (show l.Nodup from nd),
        ←List.prod_toFinset _ (show l.Nodup from nd),←prod_mul_distrib]
      exact prod_congr rfl fun z hz => if_pos (age z (List.mem_toFinset.mp hz))
    rw [fee]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (subsetProducts l S hp sub clip) nn)
    rw [sum_mul]
    refine sum_le_sum fun s hs => ?_
    rw [activePrice,if_pos (show ∀ z ∈ (built y (u,v) s).pattern.route, m ≤ z.1 from age)]
    exact (bound (built y (u,v) s) rfl).trans (mul_le_mul_of_nonneg_left
      (bonusBound f hf (mem_filter.mp hs).2.2) (mul_nonneg (by positivity) (pow_nonneg hp _)))
  refine le_trans ?_ (trailNN _ (unitNN m hp hf) l)
  refine sum_nonpos fun s _ => ?_
  rw [activePrice,if_neg (show ¬∀ z ∈ (built y (u,v) s).pattern.route, m ≤ z.1 from age)]

#print axioms pricePairs
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

import Uniform2754IncompletePrefixPricePairs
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

def unitTotal (m q L : ℕ) (p : ℚ) (f : ℤ → Spot → ℚ) :=
  let rate := fun y => unitFee m p (f y)
  ∑ y ∈ Icc (0:ℤ) (2048-L), leftBill q L rate y * rightBill q L rate y

theorem unitBound (m q L : ℕ) (w : Outline → ℚ) {c p : ℚ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (f : ℤ → Spot → ℚ) (hf : ∀ y z, 1 ≤ f y z)
    (bound : ∀ o, w o ≤ c * ((1/2:ℚ)^o.pattern.bits * p^o.pattern.degree *
      trailCost (f o.start) (finalSpots o))) :
    ∑ o ∈ reduced m q L, w o ≤ c * unitTotal m q L p f := by
  let a := fun o : Outline => (1/2:ℚ)^o.pattern.bits * p^o.pattern.degree *
    trailCost (f o.start) (finalSpots o)
  have nn (o) : 0 ≤ a o :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hp _))
      (trailNN _ (fun z => zero_le_one.trans (hf o.start z)) _)
  refine (sum_le_sum (s:=reduced m q L) (fun o _ => bound o)).trans ?_
  rw [←mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hc
  let rate := fun y => unitFee m p (f y)
  have pos (y) := unitNN m hp (hf y)
  refine reducedTotal m q L a nn rate rate pos pos ?_
  intro y _ u _ v _ nd
  refine pricePairs m q a hp y (f y) (hf y) ?_ u v nd
  intro o e
  subst y
  exact le_rfl

#print axioms unitBound
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

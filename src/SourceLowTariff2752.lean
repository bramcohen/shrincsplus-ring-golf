import SourceRankTail2752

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

open RetainPacked2752 (basePrice pay)

def lowTariff (D a on L masks : ℕ) (B : Tickets) (P : Prices)
    (ledger : List (List ℕ)) (z : ℕ) :=
  tariffDigit D a on L masks B (lowRank P) (basePrice ledger) z +
    pulseBase * 2048^(L+on) * RetainPacked2752.add
      (fun v => pay (rankTail on P v) (ticketRead D a B v 0)) masks

theorem lowTariff_eq (D a on L masks : ℕ) (B : Tickets) (P : Prices)
    (ledger : List (List ℕ)) (z : ℕ) (hz : z ≤ L) :
    lowTariff D a on L masks B P ledger z =
      tariffNum D a on L masks B P (basePrice ledger) z := by
  rw [lowTariff, tariffDigit_eq _ _ _ _ _ _ _ _ _ hz,
    tariffNum_eq _ _ _ _ _ _ _ _ _ hz, tariffNum_eq _ _ _ _ _ _ _ _ _ hz, add_eq]
  conv_lhs => rhs; rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  conv_lhs => rhs; rw [readPay, ticketRead, add_eq, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e (y : ℕ) := splitRank ledger on (L+(a-i)) (z+(a-i)) y P v
  simp only [e,
    Nat.mul_add, Finset.sum_add_distrib, readZero, Nat.mul_zero, Nat.add_zero]
  refine congrArg₂ Nat.add rfl ?_
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [if_pos rfl, show L+(a-i)+on = L+on+(a-i) by omega,
      pow_add (2048:ℕ) (L+on) (a-i)]
    ring
  · intro y _ hy
    simp [hy]

#print axioms lowTariff_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots

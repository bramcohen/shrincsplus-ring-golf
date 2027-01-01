import Uniform2752LargeFirstReadWireFunding
import Uniform2752RetainedPhysicalPrices

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Concrete
open Finset FirstCover SweepMatrix Contacts FirstCover.UnionLaw FirstCover.Refresh
open Uniform2752InteriorBandTariff
open Contacts.Sieve.Small.FirstBooks Contacts.Sieve.Large
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

theorem histories_of_funding (p : Tariff) (K : Consts) (z u d : ℕ)
    (e j : ℕ) (b : Bool) (R : ℕ)
    (fund : Tariff.Board.Funding p K (termList K 29 z u d) e j b R) :
    pricedHistories p (firstPlan 29 R) K z u d 1 e j b := by
  intro t ht S _ n δ r
  let D := FirstCover.routes.filter fun xs => FirstCover.triple xs = b
  let T := termList K 29 z u d
  let P := firstPlan 29 R
  have en : ∀ xs ∈ D, Enumerated xs :=
    fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2
  have branch : ∀ xs ∈ D, xs ∈ triples ↔ b = true := by
    intro xs hx
    rw [← (mem_filter.mp hx).2,FirstCover.triple,decide_eq_true_eq]
  constructor
  · apply Tariff.normal_price P p 1 j t S K T δ D r 0 e fund.early ht en
    apply Tariff.Board.zero_account P p 1 j t S K T δ D r 0 e en fund.unit
    exact Tariff.Board.funded_zero fund t δ D r en branch
  intro a exit
  apply Tariff.exit_price P p 1 j t S K T δ D r 0 e fund.early ht en a exit
  apply Tariff.Board.near_account P p 1 j t S K T δ D r 0 e en fund.unit fund.early a exit
  exact Tariff.Board.funded_exit fund t δ D r en branch a exit

#print axioms histories_of_funding
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Concrete

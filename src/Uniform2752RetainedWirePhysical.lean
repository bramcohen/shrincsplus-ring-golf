import Uniform2752RetainedWireHistories
import Uniform2752LargeFirstReadWireConcrete

/-! Physical pricing for the retained book. The numerical inputs are the
seven front entries, the middle-date selection bounds and the incoming
transport bounds. The pre-first and late prices are checked internally. -/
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

open Uniform2752InteriorBandTariffCheck (TK)

theorem physical_of_tables (e j : ℕ) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29))
    (hj : j < 36) (hb : FirstCover.supported 1 j b)
    (front : Tariff.Board.frontCheck e j b)
    (mid : ∀ s, j < s → s < 36 → Recorded.Selection e j b s)
    (transport : Tariff.Board.TransportSpec e j b) :
    (spec (Recorded.price e j b) (firstPlan 29 (Recorded.firstRate e j b))
      TK Wave.cap29 Q29.u Q29.d).physicalCap 1 e j b := by
  exact physical_of_priced (Recorded.price e j b) (firstPlan 29 (Recorded.firstRate e j b))
    TK Wave.cap29 Q29.u Q29.d 1 e j b hj
    (histories_of_funding (Recorded.price e j b) TK Wave.cap29 Q29.u Q29.d e j b
      (Recorded.firstRate e j b)
      (Tariff.Board.concrete_funding e j b he hj hb front transport mid))

#print axioms physical_of_tables
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Concrete

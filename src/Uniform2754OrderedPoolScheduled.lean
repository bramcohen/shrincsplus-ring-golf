import Uniform2754OrderedPoolReserve
import Uniform2754OrderedShortMenu
import Uniform2754OrderedActivationTail

namespace Uniform2754.PriceBridge.OrderedReserve

/-- A common prefix schedule across each row. The prices of retained
histories must fit every unprojected cell after the two exclusions. -/
def Retained : Prop :=
  ∃ (S : Schedule) (fallback : Fin 3 → ℕ → ℕ → ℕ → ℚ),
    RetainedBound proj (discard S) fallback

end Uniform2754.PriceBridge.OrderedReserve

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Direct Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.PriceBridge.OrderedReserve
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

open _root_.Uniform2754.PriceBridge (proj)

theorem pool_scheduled (G : Fin 3 → ℕ → ℕ) (p : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last lastF : Fin 3 → ℕ → ℕ → ℚ)
    (hp : ProjectedCells proj) (hr : Retained) (ht : OneTerminal)
    (gap : ∀ k n,29 ≤ n → n ≤ 73 → Active k n → sharedInvoice k n (G k n))
    (start : ∀ k n,29 ≤ n → n ≤ 73 → Active k n →
      ∀ j,j<26 → ∀ m,piece k n j m ≤ p k n j m)
    (shortFine : ∀ k e, AtBy fineDest k e →
      ∀ j,26≤j → j<32 → occurrenceCost (partialAt j 11) k (e+1) ≤ lastF k (e+1) j)
    (other : ∀ k e,AtEndpoint k e → ∀ j,32≤j → j<44 → ∀ m : Fin 9,
      ¬ (j < 36 ∧ (j < 33 ∨ m.val ≤ 3)) → piece k (e+1) j m ≤ p k (e+1) j m)
    (short : ∀ k e,AtEndpoint k e →
      ∀ j,32≤j → j<34 → occurrenceCost (partialAt j 11) k (e+1) ≤ last k (e+1) j) :
    largeBill (during deepRate) * 10^6 + (∑ x ∈ EndTable.reserveCells, ticks x 2) / 2^20 ≤
      programFine G (coarseBase p) endpointPriceFine last lastF + 1886773 / 2^20 := by
  obtain ⟨S,fallback,h⟩ := hr
  exact pool_reserved proj (_root_.Uniform2754.PriceBridge.OrderedReserve.discard S) G p last lastF fallback hp short_menu h ht
    (schedule_paid S proj) gap start shortFine other short

#print axioms pool_scheduled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

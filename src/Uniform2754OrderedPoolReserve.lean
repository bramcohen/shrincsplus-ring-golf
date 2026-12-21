import Uniform2754OrderedWidth
import Uniform2754OrderedPool
import Uniform2754OrderedEndpointDebit
import Uniform2754HighEndpointDebit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Direct Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.PriceBridge.OrderedReserve
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

variable (proj : Selector) (dropped : Omission)

theorem pool_reserved (G : Fin 3 → ℕ → ℕ) (p : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last lastF : Fin 3 → ℕ → ℕ → ℚ)
    (fallback : Fin 3 → ℕ → ℕ → ℕ → ℚ)
    (hp : ProjectedCells proj) (hm : ShortMenu proj) (hr : RetainedBound proj dropped fallback)
    (ht : OneTerminal) (ho : Omitted proj dropped)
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
  have price := endpoint_debit proj dropped fallback hp hm hr
  have all := pool_debit proj dropped G p last lastF price gap start shortFine other short
  have budgeted := _root_.Uniform2754.PriceBridge.OrderedReserve.program
    proj dropped G (coarseBase p) endpointPriceFine last lastF (last_of_one ht) ho
  exact le_trans (add_le_add ((le_div_iff₀ (by norm_num : (0:ℚ) < 10^6)).mp all) le_rfl) budgeted

#print axioms pool_reserved
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

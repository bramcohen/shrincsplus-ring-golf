import Uniform2754OrderedDeltaPool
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

theorem deep_of_program (G : Fin 3 → ℕ → ℕ) (p : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last lastF : Fin 3 → ℕ → ℕ → ℚ)
    (hp : ProjectedCells proj) (hr : DeltaPriced) (ht : OneTerminal)
    (gap : ∀ k n,29 ≤ n → n ≤ 73 → Active k n → sharedInvoice k n (G k n))
    (start : ∀ k n,29 ≤ n → n ≤ 73 → Active k n →
      ∀ j,j<26 → ∀ m,piece k n j m ≤ p k n j m)
    (shortFine : ∀ k e, AtBy fineDest k e →
      ∀ j,26≤j → j<32 → occurrenceCost (partialAt j 11) k (e+1) ≤ lastF k (e+1) j)
    (other : ∀ k e,AtEndpoint k e → ∀ j,32≤j → j<44 → ∀ m : Fin 9,
      ¬ (j < 36 ∧ (j < 33 ∨ m.val ≤ 3)) → piece k (e+1) j m ≤ p k (e+1) j m)
    (short : ∀ k e,AtEndpoint k e →
      ∀ j,32≤j → j<34 → occurrenceCost (partialAt j 11) k (e+1) ≤ last k (e+1) j)
    (amount : programFine G (coarseBase p) endpointPriceFine last lastF ≤
      (1059256222 : ℚ) / 2^20) :
    largeBill (during deepRate) ≤ (1012982/1000) / 10^6 := by
  have h := pool_net_delta G p last lastF hp hr ht gap start shortFine other short
  have nn : 0 ≤ (∑ x ∈ EndTable.reserveCells, ticks x 2) / 2^20 := by
    apply div_nonneg _ (by norm_num)
    exact sum_nonneg fun x _ => by unfold _root_.Uniform2754.PriceBridge.OrderedReserve.ticks; positivity
  apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 10^6)).mpr
  refine (le_add_of_nonneg_right nn).trans (h.trans ?_)
  exact (add_le_add_left (add_le_add_left amount _) _).trans (by norm_num)

#print axioms deep_of_program
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

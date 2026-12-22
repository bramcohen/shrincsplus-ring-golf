import Uniform2754OrderedDeltaCell
import Uniform2754OrderedBeforePaid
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

theorem pool_net_delta_paid (G : Fin 3 → ℕ → ℕ) (p : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last lastF : Fin 3 → ℕ → ℕ → ℚ)
    (hp : ProjectedCells proj) (hr : DeltaPriced) (ht : OneTerminal)
    (gap : BeforePaid G)
    (start : ∀ k n,29 ≤ n → n ≤ 73 → Active k n →
      ∀ j,j<26 → ∀ m,piece k n j m ≤ p k n j m)
    (shortFine : ∀ k e, AtBy fineDest k e →
      ∀ j,26≤j → j<32 → occurrenceCost (partialAt j 11) k (e+1) ≤ lastF k (e+1) j)
    (other : ∀ k e,AtEndpoint k e → ∀ j,32≤j → j<44 → ∀ m : Fin 9,
      ¬ (j < 36 ∧ (j < 33 ∨ m.val ≤ 3)) → piece k (e+1) j m ≤ p k (e+1) j m)
    (short : ∀ k e,AtEndpoint k e →
      ∀ j,32≤j → j<34 → occurrenceCost (partialAt j 11) k (e+1) ≤ last k (e+1) j) :
    largeBill (during deepRate) * 10^6 + (∑ x ∈ EndTable.reserveCells, ticks x 2) / 2^20 ≤
      programFine G (coarseBase p) endpointPriceFine last lastF + 1886773 / 2^20 + 993375 / 2^20 := by
  obtain ⟨S,δ,nn,limited,h⟩ := hr
  let D := _root_.Uniform2754.PriceBridge.OrderedReserve.discard S
  have price := delta_cell hp nn h
  have budgeted := _root_.Uniform2754.PriceBridge.OrderedReserve.program
    proj D G (coarseBase p) (revised δ endpointPriceFine) last lastF (last_of_one ht)
    (schedule_paid S proj)
  rw [revised_program, add_right_comm _ (deltaTotal δ)] at budgeted
  refine le_trans ?_ (budgeted.trans (add_le_add le_rfl limited))
  refine add_le_add ((le_div_iff₀ (by norm_num : (0:ℚ) < 10^6)).mp ?_) le_rfl
  refine poolFinePaid G _ _ last lastF gap ?_ ?_ shortFine ?_ short
  · intro k n lo hi a j hj m
    rw [augmented,extra_none _ _ _ _ _ _ (Or.inl hj),add_zero,coarseBase,if_neg (by omega)]
    exact start k n lo hi a j hj m
  · intro k e he j lo hi m
    have cell : Link.Cell k e j m := ⟨Or.inl ⟨he,lo,hi⟩,Or.inl (by omega)⟩
    have q := price k e j m cell (by rw [Link.cellWeight,if_pos hi]; exact endpoint_pos he)
    rw [Link.cellWeight,if_pos hi,if_pos hi] at q
    exact q
  intro k e he j lo hi m
  have he' := (atDest k e).mpr he
  by_cases hc : j < 36 ∧ (j < 33 ∨ m.val ≤ 3)
  · have cell : Link.Cell k e j m := ⟨Or.inr ⟨he',lo,hc.1⟩,hc.2⟩
    have q := price k e j m cell (by
      rw [Link.cellWeight,if_neg (not_lt.mpr lo)]
      exact endpoint_pos he')
    simp only [Link.cellWeight,if_neg (not_lt.mpr lo),add_zero] at q
    rw [augmented,coarseBase,if_pos ⟨lo,hc⟩]
    exact q
  have off : ¬ Link.Cell k e j m := by
    rintro ⟨a|a,b⟩
    · omega
    exact hc ⟨a.2.2,b⟩
  rw [augmented,coarseBase,if_neg (by tauto),_root_.Uniform2754.PriceBridge.OrderedReserve.extra,Nat.add_sub_cancel,
    if_neg (fun h => off h.1),add_zero]
  exact other k e he j lo hi m hc

theorem pool_net_delta (G : Fin 3 → ℕ → ℕ) (p : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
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
      ∀ j,32≤j → j<34 → occurrenceCost (partialAt j 11) k (e+1) ≤ last k (e+1) j) :
    largeBill (during deepRate) * 10^6 + (∑ x ∈ EndTable.reserveCells, ticks x 2) / 2^20 ≤
      programFine G (coarseBase p) endpointPriceFine last lastF + 1886773 / 2^20 + 993375 / 2^20 :=
  pool_net_delta_paid G p last lastF hp hr ht (BeforePaid.of_shared gap)
    start shortFine other short

#print axioms pool_net_delta_paid
#print axioms pool_net_delta
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

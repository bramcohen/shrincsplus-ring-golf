import Uniform2754OrderedDeepBudget
import Uniform2754OrderedDeepTotals
import Uniform2754OrderedGapFees
import Uniform2754OrderedStartBound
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

theorem deep_of_allocated (G S F C : Fin 3 → ℕ → ℕ) (p late : PiecePrices)
    (last lastF : Fin 3 → ℕ → ℕ → ℚ)
    (hp : ProjectedCells proj) (hr : DeltaPriced) (ht : OneTerminal)
    (gap : BeforePaid G) (start : StartBound S p)
    (cap : RepairTotal.ticks S + RepairTotal.ticks G + RepairTotal.ticks F + RepairTotal.ticks C ≤ 1059256222)
    (shortFine : ∀ k e, AtBy fineDest k e →
      ∀ j,26≤j → j<32 → occurrenceCost (partialAt j 11) k (e+1) ≤ lastF k (e+1) j)
    (other : ∀ k e,AtEndpoint k e → ∀ j,32≤j → j<44 → ∀ m : Fin 9,
      ¬ (j < 36 ∧ (j < 33 ∨ m.val ≤ 3)) → piece k (e+1) j m ≤ late k (e+1) j m)
    (short : ∀ k e,AtEndpoint k e →
      ∀ j,32≤j → j<34 → occurrenceCost (partialAt j 11) k (e+1) ≤ last k (e+1) j)
    (fine : ∀ k i, i < 98 → AtBy fineDest k i →
      weightBy fineDest k i * partBill 26 32 (endpointPriceFine k (i+1)) (lastF k (i+1)) ≤
        ((F k (i+1) : ℕ) : ℚ) / 2^20)
    (coarse : ∀ k i, i < 98 → AtBy HighSource.dest k i →
      weightBy HighSource.dest k i * partBill 32 44 (coarseBase late k (i+1)) (last k (i+1)) ≤
        ((C k (i+1) : ℕ) : ℚ) / 2^20) :
    largeBill (during deepRate) ≤ (1012982/1000) / 10^6 := by
  let fees := joinPrices p late
  have h : StartBound S fees := start.join late
  refine deep_of_program G fees last lastF hp hr ht gap h.cover shortFine ?_ short ?_
  · intro k e he j lo hi m off
    simpa only [fees,joinPrices,if_neg (by omega : ¬j<26)] using other k e he j lo hi m off
  refine program_of_totals G S F C fees last lastF ?_ ?_ fine ?_
  · unfold RepairTotal.ticks at cap
    simpa only [sum_add_distrib] using cap
  · intro k i hi a
    refine le_trans ?_ (h.cost k i hi a)
    unfold startBill
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j.val < 26
    · simp [hj,coarseBase,show ¬32 ≤ j.val by omega]
    simp [hj]
  · intro k i hi a
    have eq : partBill 32 44 (coarseBase fees k (i+1)) (last k (i+1)) =
        partBill 32 44 (coarseBase late k (i+1)) (last k (i+1)) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : 32 ≤ j.val ∧ j.val < 44
      · simp only [if_pos hj,coarseBase,fees,joinPrices,if_neg (by omega : ¬j.val<26)]
      simp only [if_neg hj]
    rw [eq]
    exact coarse k i hi a

theorem deep_of_accounts (S F C : Fin 3 → ℕ → ℕ) (p late : PiecePrices)
    (last lastF : Fin 3 → ℕ → ℕ → ℚ)
    (hp : ProjectedCells proj) (hr : DeltaPriced) (ht : OneTerminal)
    (gap : BeforePaid gapFee) (start : StartBound S p)
    (cap : RepairTotal.ticks S + RepairTotal.ticks F + RepairTotal.ticks C ≤ 557441825)
    (shortFine : ∀ k e, AtBy fineDest k e →
      ∀ j,26≤j → j<32 → occurrenceCost (partialAt j 11) k (e+1) ≤ lastF k (e+1) j)
    (other : ∀ k e,AtEndpoint k e → ∀ j,32≤j → j<44 → ∀ m : Fin 9,
      ¬ (j < 36 ∧ (j < 33 ∨ m.val ≤ 3)) → piece k (e+1) j m ≤ late k (e+1) j m)
    (short : ∀ k e,AtEndpoint k e →
      ∀ j,32≤j → j<34 → occurrenceCost (partialAt j 11) k (e+1) ≤ last k (e+1) j)
    (fine : ∀ k i, i < 98 → AtBy fineDest k i →
      weightBy fineDest k i * partBill 26 32 (endpointPriceFine k (i+1)) (lastF k (i+1)) ≤
        ((F k (i+1) : ℕ) : ℚ) / 2^20)
    (coarse : ∀ k i, i < 98 → AtBy HighSource.dest k i →
      weightBy HighSource.dest k i * partBill 32 44 (coarseBase late k (i+1)) (last k (i+1)) ≤
        ((C k (i+1) : ℕ) : ℚ) / 2^20) :
    largeBill (during deepRate) ≤ (1012982/1000) / 10^6 := by
  refine deep_of_allocated gapFee S F C p late last lastF hp hr ht gap start ?_
    shortFine other short fine coarse
  rw [gapFee_sum]
  omega

#print axioms deep_of_accounts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

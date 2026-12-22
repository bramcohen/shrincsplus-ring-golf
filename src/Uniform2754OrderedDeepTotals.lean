import Uniform2754OrderedDeepAmount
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

open _root_.Uniform2754.PriceBridge.Deep

/-- Allow all four accounts to move between loads before applying the global cap. -/
theorem program_of_totals (G S F C : Fin 3 → ℕ → ℕ) (p : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last lastF : Fin 3 → ℕ → ℕ → ℚ)
    (total : (∑ k : Fin 3, ∑ i ∈ range 98,
      (S k (i+1) + G k (i+1) + F k (i+1) + C k (i+1))) ≤ 1059256222)
    (start : ∀ k i, i < 98 → Active k (i+1) →
      startBill k (i+1) (coarseBase p k (i+1)) ≤
        ((S k (i+1) : ℕ) : ℚ) / 2^20)
    (fine : ∀ k i, i < 98 → AtBy fineDest k i →
      weightBy fineDest k i * partBill 26 32 (endpointPriceFine k (i+1)) (lastF k (i+1)) ≤
        ((F k (i+1) : ℕ) : ℚ) / 2^20)
    (coarse : ∀ k i, i < 98 → AtBy HighSource.dest k i →
      weightBy HighSource.dest k i * partBill 32 44 (coarseBase p k (i+1)) (last k (i+1)) ≤
        ((C k (i+1) : ℕ) : ℚ) / 2^20) :
    programFine G (coarseBase p) endpointPriceFine last lastF ≤
      (1059256222 : ℚ) / 2^20 := by
  let T := fun k n => S k n + G k n + F k n + C k n
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (show ((∑ k : Fin 3, ∑ i ∈ range 98, T k (i+1) : ℕ) : ℚ) ≤ 1059256222 by
      exact_mod_cast total) (by norm_num : (0:ℚ) ≤ 2^20))
  unfold programFine programBy
  simp only [Nat.cast_sum,sum_div]
  refine sum_le_sum fun k _ => sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  simp only [T,Nat.cast_add,add_div]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · split
    · exact add_le_add (start k i hi' ‹_›) le_rfl
    positivity
  · split
    · exact fine k i hi' ‹_›
    positivity
  · split
    · exact coarse k i hi' ‹_›
    positivity

#print axioms program_of_totals
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

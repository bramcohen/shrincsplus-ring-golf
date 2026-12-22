import Uniform2754OrderedDeepTicks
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

open _root_.Uniform2754.PriceBridge.Deep

/-- Three accounts for costs above the per-load schedule. The first covers
active loads and the other two cover the corresponding endpoint groups. -/
structure Excess where
  start : Fin 3 → ℕ → ℕ
  fine : Fin 3 → ℕ → ℕ
  coarse : Fin 3 → ℕ → ℕ

def Excess.used (E : Excess) (k : Fin 3) (n : ℕ) :=
  E.start k n + E.fine k n + E.coarse k n

theorem program_of_allocations (p : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last lastF : Fin 3 → ℕ → ℕ → ℚ) (E : Excess)
    (extra : (∑ k : Fin 3, ∑ i ∈ range 98, E.used k (i+1)) ≤ 4114210 + 57472 + 7279215)
    (start : ∀ k i, i < 98 → Active k (i+1) →
      startBill k (i+1) (coarseBase p k (i+1)) ≤
        (((_root_.Uniform2754.PriceBridge.Deep.schedule k.val (i+1)).start + E.start k (i+1) : ℕ) : ℚ) / 2^20)
    (fine : ∀ k i, i < 98 → AtBy fineDest k i →
      weightBy fineDest k i * partBill 26 32 (endpointPriceFine k (i+1)) (lastF k (i+1)) ≤
        (((_root_.Uniform2754.PriceBridge.Deep.schedule k.val (i+1)).fine + E.fine k (i+1) : ℕ) : ℚ) / 2^20)
    (coarse : ∀ k i, i < 98 → AtBy HighSource.dest k i →
      weightBy HighSource.dest k i * partBill 32 44 (coarseBase p k (i+1)) (last k (i+1)) ≤
        (((_root_.Uniform2754.PriceBridge.Deep.schedule k.val (i+1)).coarse + E.coarse k (i+1) : ℕ) : ℚ) / 2^20) :
    programFine gapPlan (coarseBase p) endpointPriceFine last lastF ≤
      (1059256222 : ℚ) / 2^20 := by
  let T := fun k n => booked k n + E.used k n
  have total : (∑ k : Fin 3, ∑ i ∈ range 98, T k (i+1)) ≤ 1059256222 := by
    simp only [T,sum_add_distrib,booked_sum]
    exact (Nat.add_le_add_left extra _).trans_eq with_reserves
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (show ((∑ k : Fin 3, ∑ i ∈ range 98, T k (i+1) : ℕ) : ℚ) ≤ 1059256222 by
      exact_mod_cast total) (by norm_num : (0:ℚ) ≤ 2^20))
  unfold programFine programBy
  simp only [Nat.cast_sum,sum_div]
  refine sum_le_sum fun k _ => sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  let a := _root_.Uniform2754.PriceBridge.Deep.schedule k.val (i+1)
  have eq : (T k (i+1) : ℚ) / 2^20 =
      ((((a.start + E.start k (i+1) : ℕ) : ℚ) / 2^20 + (gapPlan k (i+1) : ℚ) / 2^20) +
      ((a.fine + E.fine k (i+1) : ℕ) : ℚ) / 2^20) +
      ((a.coarse + E.coarse k (i+1) : ℕ) : ℚ) / 2^20 := by
    simp only [T,booked,Excess.used,gapPlan,a,Nat.cast_add]
    ring
  rw [eq]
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

#print axioms program_of_allocations
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

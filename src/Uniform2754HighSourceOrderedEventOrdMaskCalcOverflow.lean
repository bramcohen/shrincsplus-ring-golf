import Uniform2754HighSourceOrderedEventOrdMaskCalcTable
import Uniform2754HighSourceOrderedEventOrdOverflowProduct

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (a : ℕ) (xs ys : List Helper)
  (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (n : ℕ)

theorem overflow_table (ht : a+4 ≤ 46) (hi : ∀ i ∈ xs, FitsHelper k x a i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    iidValue k x a xs (groupPay paid fee tail n) ≤
      (xs.map (fun i => probability i.keep)).prod *
        maskTable k a none paid fee tail n ((xs ++ ys).map force) := by
  rw [←table_ordinary]
  exact overflow_le k x a xs ys paid fee tail n ht hi hf hn hm

theorem overflow_front_table (d : Fin 4) (ht : a+4 ≤ 46) (hi : ∀ i ∈ xs, FitsHelper k x a i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    iidValue k x a xs (frontGroup paid fee tail n d) ≤
      (xs.map (fun i => probability i.keep)).prod *
        maskTable k a none paid fee tail n ((xs ++ ys).map force) := by
  rw [←table_ordinary]
  exact overflow_front k x a xs ys paid fee tail n d ht hi hf hn hm

#print axioms overflow_table
#print axioms overflow_front_table
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

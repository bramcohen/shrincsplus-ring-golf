import Uniform2754HighSourceOrderedEventOrdMaskCalcTable

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (a : ℕ) (xs : List Helper)
  (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (n : ℕ)

theorem direct_table (ht : a+4 ≤ 46) (hi : ∀ i ∈ xs, FitsHelper k x a i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    iidValue k x a xs (groupPay paid fee tail n) ≤
      (xs.map (fun i => probability i.keep)).prod * maskTable k a none paid fee tail n xs := by
  rw [←table_ordinary]
  exact product_le k x a xs paid fee tail n ht hi hf hn hm

theorem direct_front_table (d : Fin 4) (ht : a+4 ≤ 46) (hi : ∀ i ∈ xs, FitsHelper k x a i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    iidValue k x a xs (frontGroup paid fee tail n d) ≤
      (2046/2045 : ℚ)^(xs.length * d.val) * ((xs.map (fun i => probability i.keep)).prod *
        maskTable k a (some d) paid fee tail n xs) := by
  rw [←table_front]
  exact product_front k x a xs paid fee tail n d ht hi hf hn hm

#print axioms direct_table
#print axioms direct_front_table
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

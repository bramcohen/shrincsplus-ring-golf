import Uniform2752LargeFirstReadSieveShortSum
import Uniform2752LargeFirstReadSieveLongSum

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

open Uniform2752InteriorBandSieveUpperRef (extraRef partialRef mainH HRef ceildiv T)
open Uniform2752InteriorBandSieveBinsRef (FAR NEAR)
open Uniform2752InteriorBandSieveShortRef (MAXM)
namespace Column

theorem bill (q r col h : ℕ) (lo : 29 ≤ q) :
    ∑ i ∈ range (1 + min q 33), (columnPrices q r col h i).bill ≤
      (HRef q r (capsOf q (FirstBooks.K q)) h col : ℚ) / SCALE := by
  simp only [Prices.bill,sum_add_distrib,HRef,mainH,range_sum,Nat.cast_add,Nat.cast_sum,
    add_div,sum_div]
  rw [add_comm]
  refine add_le_add (sum_le_sum fun i _ => ?_) ?_
  · split
    · exact (long_sum q r col h i).trans (scaled_round _ _)
    next out =>
      rw [long_zero q r col h i (lt_of_not_ge out),Nat.cast_zero,zero_div]
  let short := fun i => ∑ k ∈ keys i, (coefficient k : ℚ) * (columnPrices q r col h i).short k
  have eq : ∑ i ∈ range (MAXM+1), short i = ∑ i ∈ range (1 + min q 33), short i := by
    refine sum_subset (range_mono (by unfold MAXM; omega)) fun i _ hi => ?_
    exact short_zero q _ _ _ _ (not_lt.mp (mt mem_range.mpr hi))
  rw [← eq]
  exact sum_le_sum fun i _ => (short_sum q r col h i).trans (scaled_round _ _)

#print axioms bill
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

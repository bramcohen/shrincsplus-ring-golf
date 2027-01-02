import Uniform2752LargeFirstReadSieveBill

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

open Uniform2752InteriorBandSieveUpperRef (upperRef HRef sieveRef)
open Uniform2752InteriorBandSieveExtraGroup (foldl_max_le)
namespace Column

theorem column_max (q r first z h : ℕ) (hz : z < 7) (hh : h ≤ 7) :
    ∑ f ∈ range 3, (if min first 2 ≤ f then
      HRef q r (capsOf q (FirstBooks.K q)) h (7*f+z) else 0) ≤
      (upperRef q r first false (FirstBooks.K q)).getD z 0 := by
  have hf : min first 2 < 3 := by omega
  simp only [upperRef,sieveRef,Bool.false_eq_true,if_false,List.getD_eq_getElem?_getD,
    List.getElem?_map,List.getElem?_range hf,List.getElem?_range hz,Option.map_some,
    Option.getD_some]
  apply ((foldl_max_le _ _ _).mp le_rfl).2
  exact List.mem_map.mpr ⟨h,List.mem_range.mpr (by unfold CUT; omega),range_sum _ _⟩

theorem front (q r first z h : ℕ) (lo : 29 ≤ q) (hz : z < 7) (hh : h ≤ 7) :
    ∑ f ∈ (range 3).filter (min first 2 ≤ ·),
      ∑ i ∈ range (1 + min q 33), (columnPrices q r (7*f+z) h i).bill ≤
    ((upperRef q r first false (FirstBooks.K q)).getD z 0 : ℚ) / SCALE := by
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (column_max q r first z h hz hh)) (Nat.cast_nonneg _))
  rw [sum_filter,Nat.cast_sum,sum_div]
  refine sum_le_sum fun f _ => ?_
  split
  · exact bill q r _ h lo
  simp

#print axioms front
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

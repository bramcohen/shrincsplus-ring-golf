import Uniform2754OrderedCoverageCheck
import Uniform2754OrderedDebitLedger

namespace Uniform2754.PriceBridge.OrderedReserve
open Uniform2754.OrderedMenu

theorem short_of_coverage (h : SizeCoverage) : ShortMenu proj := by
  intro k n j m hc ho
  have lo := (cell_range hc).1
  have he : n-1+1=n := by omega
  have hs := unprojected_size_le h hc (by rw [he]; exact ho)
  unfold maxSize at hs
  split_ifs at hs <;> omega

theorem short_menu : ShortMenu proj := short_of_coverage size_coverage_holds

#print axioms short_menu
end Uniform2754.PriceBridge.OrderedReserve

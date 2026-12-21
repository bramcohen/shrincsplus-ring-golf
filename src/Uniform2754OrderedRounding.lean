import Uniform2754OrderedRound00
import Uniform2754OrderedRound01
import Uniform2754OrderedRound02
import Uniform2754OrderedRound10
import Uniform2754OrderedRound11
import Uniform2754OrderedRound12

namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
set_option maxRecDepth 30000

theorem rounded : Rounded := by
  rintro ⟨p,k,n⟩ hx _
  unfold EndTable.reserveCells at hx
  obtain ⟨hp,hk,hn⟩ := (show p ∈ Icc 0 1 ∧ k ∈ Icc 0 2 ∧ n ∈ Icc 29 77 from by
    simpa only [mem_product] using hx)
  obtain hp' := (mem_Icc.mp hp).2
  obtain hk' := (mem_Icc.mp hk).2
  interval_cases p <;> interval_cases k
  · exact rounded00 n hn
  · exact rounded01 n hn
  · exact rounded02 n hn
  · exact rounded10 n hn
  · exact rounded11 n hn
  · exact rounded12 n hn

theorem physical_of_early (proj : Selector)
    (early : ∀ x ∈ EndTable.reserveCells, rowWeight x ≠ 0 →
      OrderedViews.Terminal12 (width x) x.2.2) : PhysicalBound proj :=
  physical_of_terminal proj rounded early

#print axioms rounded
#print axioms physical_of_early
end Uniform2754.PriceBridge.OrderedReserve

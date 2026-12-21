import Uniform2754OrderedSkipCover

namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
set_option maxRecDepth 50000
set_option maxHeartbeats 8500000

theorem skip00 :
    ∀ n ∈ Icc 29 77, skipProjection (0,0,n) ≤ ticks (0,0,n) 1 := by
  decide +kernel

theorem skip01 :
    ∀ n ∈ Icc 29 77, skipProjection (0,1,n) ≤ ticks (0,1,n) 1 := by
  decide +kernel

theorem skip02 :
    ∀ n ∈ Icc 29 77, skipProjection (0,2,n) ≤ ticks (0,2,n) 1 := by
  decide +kernel

theorem skip10 :
    ∀ n ∈ Icc 29 77, skipProjection (1,0,n) ≤ ticks (1,0,n) 1 := by
  decide +kernel

theorem skip11 :
    ∀ n ∈ Icc 29 77, skipProjection (1,1,n) ≤ ticks (1,1,n) 1 := by
  decide +kernel

theorem skip12 :
    ∀ n ∈ Icc 29 77, skipProjection (1,2,n) ≤ ticks (1,2,n) 1 := by
  decide +kernel

theorem skip_rounding : SkipRounded := by
  rintro ⟨p,k,n⟩ hx
  unfold EndTable.reserveCells at hx
  obtain ⟨hp,hk,hn⟩ := (show p ∈ Icc 0 1 ∧ k ∈ Icc 0 2 ∧ n ∈ Icc 29 77 from by
    simpa only [mem_product] using hx)
  obtain hp' := (mem_Icc.mp hp).2
  obtain hk' := (mem_Icc.mp hk).2
  interval_cases p <;> interval_cases k
  · exact skip00 n hn
  · exact skip01 n hn
  · exact skip02 n hn
  · exact skip10 n hn
  · exact skip11 n hn
  · exact skip12 n hn

#print axioms skip_rounding
end Uniform2754.PriceBridge.OrderedReserve

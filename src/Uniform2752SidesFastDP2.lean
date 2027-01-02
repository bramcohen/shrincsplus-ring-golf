import Uniform2752SidesFastDP

/-! # Flat-array `fastCostNat` verification for `g = 15..28` (C1 half 2) -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides

set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

theorem fastCost_15_28 :
    (List.range' 15 14).all (fun g => decide (fastCostNat g = fastCostNum g)) = true := by
  decide +kernel

theorem fastCost_eq_15_28 (g : ℕ) (h1 : 15 ≤ g) (h2 : g ≤ 28) :
    fastCostNat g = fastCostNum g :=
  of_decide_eq_true (List.all_eq_true.mp fastCost_15_28 g (List.mem_range'_1.mpr ⟨h1, by omega⟩))

#print axioms fastCost_eq_15_28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides

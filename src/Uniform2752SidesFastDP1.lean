import Uniform2752SidesFastDP

/-! # Flat-array `fastCostNat` verification for `g = 1..14` (C1 half 1) -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides

set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

theorem fastCost_1_14 :
    (List.range' 1 14).all (fun g => decide (fastCostNat g = fastCostNum g)) = true := by
  decide +kernel

theorem fastCost_eq_1_14 (g : ℕ) (h1 : 1 ≤ g) (h2 : g ≤ 14) :
    fastCostNat g = fastCostNum g :=
  of_decide_eq_true (List.all_eq_true.mp fastCost_1_14 g (List.mem_range'_1.mpr ⟨h1, by omega⟩))

#print axioms fastCost_eq_1_14
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides

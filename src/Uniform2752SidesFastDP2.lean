import Uniform2752SidesFastDP
import Uniform2752SidesCheck15
import Uniform2752SidesCheck16
import Uniform2752SidesCheck17
import Uniform2752SidesCheck18
import Uniform2752SidesCheck19
import Uniform2752SidesCheck20
import Uniform2752SidesCheck21
import Uniform2752SidesCheck22
import Uniform2752SidesCheck23
import Uniform2752SidesCheck24
import Uniform2752SidesCheck25
import Uniform2752SidesCheck26
import Uniform2752SidesCheck27
import Uniform2752SidesCheck28

/-! # Flat-array `fastCostNat` verification for `g = 15..28` (C1 half 2) -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides

theorem fastCost_eq_15_28 (g : ℕ) (h1 : 15 ≤ g) (h2 : g ≤ 28) :
    fastCostNat g = fastCostNum g := by
  rcases (by omega : g = 15 ∨ g = 16 ∨ g = 17 ∨ g = 18 ∨ g = 19 ∨ g = 20 ∨ g = 21 ∨ g = 22 ∨ g = 23 ∨ g = 24 ∨ g = 25 ∨ g = 26 ∨ g = 27 ∨ g = 28) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fastCost_15
  · exact fastCost_16
  · exact fastCost_17
  · exact fastCost_18
  · exact fastCost_19
  · exact fastCost_20
  · exact fastCost_21
  · exact fastCost_22
  · exact fastCost_23
  · exact fastCost_24
  · exact fastCost_25
  · exact fastCost_26
  · exact fastCost_27
  · exact fastCost_28

theorem fastCost_15_28 :
    (List.range' 15 14).all (fun g => decide (fastCostNat g = fastCostNum g)) = true :=
  List.all_eq_true.mpr fun g hg => by
    have h := List.mem_range'_1.mp hg
    exact decide_eq_true (fastCost_eq_15_28 g h.1 (by omega))

#print axioms fastCost_eq_15_28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides

import Uniform2752SidesFastDP
import Uniform2752SidesCheck01
import Uniform2752SidesCheck02
import Uniform2752SidesCheck03
import Uniform2752SidesCheck04
import Uniform2752SidesCheck05
import Uniform2752SidesCheck06
import Uniform2752SidesCheck07
import Uniform2752SidesCheck08
import Uniform2752SidesCheck09
import Uniform2752SidesCheck10
import Uniform2752SidesCheck11
import Uniform2752SidesCheck12
import Uniform2752SidesCheck13
import Uniform2752SidesCheck14

/-! # Flat-array `fastCostNat` verification for `g = 1..14` (C1 half 1) -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides

theorem fastCost_eq_1_14 (g : ℕ) (h1 : 1 ≤ g) (h2 : g ≤ 14) :
    fastCostNat g = fastCostNum g := by
  rcases (by omega : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 ∨ g = 9 ∨ g = 10 ∨ g = 11 ∨ g = 12 ∨ g = 13 ∨ g = 14) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fastCost_1
  · exact fastCost_2
  · exact fastCost_3
  · exact fastCost_4
  · exact fastCost_5
  · exact fastCost_6
  · exact fastCost_7
  · exact fastCost_8
  · exact fastCost_9
  · exact fastCost_10
  · exact fastCost_11
  · exact fastCost_12
  · exact fastCost_13
  · exact fastCost_14

theorem fastCost_1_14 :
    (List.range' 1 14).all (fun g => decide (fastCostNat g = fastCostNum g)) = true :=
  List.all_eq_true.mpr fun g hg => by
    have h := List.mem_range'_1.mp hg
    exact decide_eq_true (fastCost_eq_1_14 g h.1 (by omega))

#print axioms fastCost_eq_1_14
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides

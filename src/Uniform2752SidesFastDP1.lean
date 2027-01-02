import Uniform2752SidesFastDP

/-! # Flat-array `fastCostNat` verification for `g = 1..14` (C1 half 1) -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides

set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

private theorem c1 : fastCostNat 1 = fastCostNum 1 := by decide +kernel
private theorem c2 : fastCostNat 2 = fastCostNum 2 := by decide +kernel
private theorem c3 : fastCostNat 3 = fastCostNum 3 := by decide +kernel
private theorem c4 : fastCostNat 4 = fastCostNum 4 := by decide +kernel
private theorem c5 : fastCostNat 5 = fastCostNum 5 := by decide +kernel
private theorem c6 : fastCostNat 6 = fastCostNum 6 := by decide +kernel
private theorem c7 : fastCostNat 7 = fastCostNum 7 := by decide +kernel
private theorem c8 : fastCostNat 8 = fastCostNum 8 := by decide +kernel
private theorem c9 : fastCostNat 9 = fastCostNum 9 := by decide +kernel
private theorem c10 : fastCostNat 10 = fastCostNum 10 := by decide +kernel
private theorem c11 : fastCostNat 11 = fastCostNum 11 := by decide +kernel
private theorem c12 : fastCostNat 12 = fastCostNum 12 := by decide +kernel
private theorem c13 : fastCostNat 13 = fastCostNum 13 := by decide +kernel
private theorem c14 : fastCostNat 14 = fastCostNum 14 := by decide +kernel

theorem fastCost_eq_1_14 (g : ℕ) (h1 : 1 ≤ g) (h2 : g ≤ 14) :
    fastCostNat g = fastCostNum g := by
  have h : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 ∨ g = 9 ∨ g = 10 ∨ g = 11 ∨ g = 12 ∨ g = 13 ∨ g = 14 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14

theorem fastCost_1_14 :
    (List.range' 1 14).all (fun g => decide (fastCostNat g = fastCostNum g)) = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have h := List.mem_range'_1.mp hg
  exact decide_eq_true (fastCost_eq_1_14 g h.1 (by omega))

#print axioms fastCost_eq_1_14
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides

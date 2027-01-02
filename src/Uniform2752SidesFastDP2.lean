import Uniform2752SidesFastDP

/-! # Flat-array `fastCostNat` verification for `g = 15..28` (C1 half 2) -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides

set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

private theorem c15 : fastCostNat 15 = fastCostNum 15 := by decide +kernel
private theorem c16 : fastCostNat 16 = fastCostNum 16 := by decide +kernel
private theorem c17 : fastCostNat 17 = fastCostNum 17 := by decide +kernel
private theorem c18 : fastCostNat 18 = fastCostNum 18 := by decide +kernel
private theorem c19 : fastCostNat 19 = fastCostNum 19 := by decide +kernel
private theorem c20 : fastCostNat 20 = fastCostNum 20 := by decide +kernel
private theorem c21 : fastCostNat 21 = fastCostNum 21 := by decide +kernel
private theorem c22 : fastCostNat 22 = fastCostNum 22 := by decide +kernel
private theorem c23 : fastCostNat 23 = fastCostNum 23 := by decide +kernel
private theorem c24 : fastCostNat 24 = fastCostNum 24 := by decide +kernel
private theorem c25 : fastCostNat 25 = fastCostNum 25 := by decide +kernel
private theorem c26 : fastCostNat 26 = fastCostNum 26 := by decide +kernel
private theorem c27 : fastCostNat 27 = fastCostNum 27 := by decide +kernel
private theorem c28 : fastCostNat 28 = fastCostNum 28 := by decide +kernel

theorem fastCost_eq_15_28 (g : ℕ) (h1 : 15 ≤ g) (h2 : g ≤ 28) :
    fastCostNat g = fastCostNum g := by
  have h : g = 15 ∨ g = 16 ∨ g = 17 ∨ g = 18 ∨ g = 19 ∨ g = 20 ∨ g = 21 ∨ g = 22 ∨ g = 23 ∨ g = 24 ∨ g = 25 ∨ g = 26 ∨ g = 27 ∨ g = 28 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28

theorem fastCost_15_28 :
    (List.range' 15 14).all (fun g => decide (fastCostNat g = fastCostNum g)) = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have h := List.mem_range'_1.mp hg
  exact decide_eq_true (fastCost_eq_15_28 g h.1 (by omega))

#print axioms fastCost_eq_15_28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides

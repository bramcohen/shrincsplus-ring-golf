import Alias29PinFast
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
set_option maxHeartbeats 55000000
set_option maxRecDepth 30000
theorem fiveCounts : ∀ h : Fin 8, (lastRoutes (h.val+1) 5).length ≤ 27 := by
  intro h
  rw [sameLast _ 5 (by decide)]
  fin_cases h <;> decide +kernel
theorem sixCounts : ∀ h : Fin 8, (lastRoutes (h.val+1) 6).length ≤ 84 := by
  intro h
  rw [sameLast _ 6 (by decide)]
  fin_cases h <;> decide +kernel
#print axioms fiveCounts
#print axioms sixCounts
end Short2755.Primary.RootGame.Alias29.Reentry.Cover

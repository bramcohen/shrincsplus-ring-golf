import Alias29PinHalfRoutes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
def smallCount (m : ℕ) := match m with
  | 1 | 2 => 1
  | 3 => 3
  | 4 => 8
  | _ => 0
theorem smallCounts : ∀ h : Fin 8, ∀ n : Fin 5,
    (lastRoutes (h.val+1) n.val).length ≤ smallCount n.val := by decide +kernel
#print axioms smallCounts
end Short2755.Primary.RootGame.Alias29.Reentry.Cover

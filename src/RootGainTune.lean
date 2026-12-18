import RootGainNum
namespace Short2755.Primary.RootGame.Gain
open Windows Credit Coverage
set_option maxHeartbeats 160000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
theorem tuned (w : Row) (hw : w ∈ tightTable) : OK .equal (tune w) := by
  by_cases h : w.cap = 1024
  · have e : w = tightG := by
      simp [tightTable] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exfalso; revert h; decide +kernel
    rw [e]
    exact tunedG.1
  · simpa [tune,h] using checked .equal w hw

theorem standard (w : Row) (hw : w ∈ tightTable) :
    Primary.allowance * bill w (tape131 .equal w) ≤ ordinary/2^127 := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms standard
#print axioms tuned
end Short2755.Primary.RootGame.Gain

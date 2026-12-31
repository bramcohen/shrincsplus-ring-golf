import Alias29ContactsPairInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 10800
variable (u b q s : ℕ) (w : Window) (i j : Bool) (B : Bill) (cut : ℕ)
def lanes (e l : ℕ) (x : Bool) := if x then l else e
def scheduleAt (e l : ℕ) :=
 if w.k+w.x+e+l ≤ q then
  (subtotal u b q w i j (lanes e l) B (decide (cut≤w.k+e+l)):ℚ) /
   costUnit b (w.k+e+l) / s
 else 0
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

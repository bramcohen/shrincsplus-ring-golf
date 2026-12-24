import Uniform2754Budget
import Uniform2754Margin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 65000

theorem oldRoom {a b c d e : ℚ}
    (ha : a ≤ review (96064949/10^5)) (hb : b ≤ review (96064949/10^5))
    (hc : c ≤ review (96064949/10^5)) (hd : d ≤ review (96064949/10^5))
    (he : e ≤ review (96064949/10^5)) :
    fits (2510+a) (3089+b) (1136+c) (86+d) (101+e) (96064949/200000) := by
  have total := reviewBound ha hb hc hd he
  unfold fits pool dust pad scale
  unfold review at *
  refine ⟨?_,?_,?_⟩
  · linarith only [total,direct_scaled]
  · linarith only [ha,hb,mean_scaled]
  · linarith only [hc,hd,he]
#print axioms oldRoom
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754

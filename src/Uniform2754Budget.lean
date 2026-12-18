import Uniform2754Reprice
import Uniform2754Margin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 65000

theorem proposedDirect : tableCost (earlyPrice false)*10^6 ≤ 1285737036/10^5 := by
  decide +kernel
theorem proposedMean : tableCost (earlyPrice true)*10^6 ≤ 2840308814/10^5 := by
  decide +kernel
-- The five increments are measured after scaling and rounding.
def review (room : ℚ) := room / 5 / 2
theorem reviewBound {room a b c d e : ℚ}
    (ha : a ≤ review room) (hb : b ≤ review room) (hc : c ≤ review room)
    (hd : d ≤ review room) (he : e ≤ review room) :
    a+b+c+d+e ≤ room/2 := by
  unfold review at *
  linarith

def fitsWith (cost avg p l d v tail spare : ℚ) :=
  cost + p + l + scale + d + v + tail + dust + pad + spare ≤ 22400 ∧
  avg+p+l ≤ 40000 ∧ d+v+tail+dust+pad ≤ 3200

theorem newRoom {cost avg a b c d e : ℚ}
    (hcost : cost ≤ scale * (tableCost (earlyPrice false)*10^6))
    (havg : avg ≤ scale * (tableCost (earlyPrice true)*10^6))
    (ha : a ≤ review (140833386/10^5)) (hb : b ≤ review (140833386/10^5))
    (hc : c ≤ review (140833386/10^5)) (hd : d ≤ review (140833386/10^5))
    (he : e ≤ review (140833386/10^5)) :
    fitsWith cost avg (2510+a) (3089+b) (1136+c) (86+d) (101+e) (70416693/10^5) := by
  have total := reviewBound ha hb hc hd he
  unfold fitsWith dust pad scale
  unfold scale at hcost havg
  unfold review at *
  refine ⟨?_,?_,?_⟩
  · linarith only [total,hcost,proposedDirect]
  · linarith only [ha,hb,havg,proposedMean]
  · linarith only [hc,hd,he]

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
#print axioms newRoom
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754

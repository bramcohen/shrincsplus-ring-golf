import Uniform2754Certified
import Uniform2754Tail
import Alias29Balance

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754
open Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def charge (x : ℚ) := Uniform2754.scale * (x * 10^6)

structure Prices (p l d v : ℚ) : Prop where
  paired : charge (smallBill pairedRate) ≤ p
  ordinary : charge (smallBill deepRate) ≤ l
  deep : charge (largeBill (during deepRate)) ≤ d
  both : charge (largeBill (during bothRate)) ≤ v

def regularCost := charge (actualGrid.sumFee Load.directFee + External.reserve)
def heavyCost := charge (actualHeavy.pooledCost + 2/10^16) + Uniform2754.pad
def Fits (room : ℚ) : Prop :=
  regularCost + heavyCost + room ≤ 22400 ∧
  charge (actualGrid.sumFee Load.linearFee) ≤ 40000 ∧ heavyCost ≤ 3200

theorem mono {x y : ℚ} (h : x ≤ y) : charge x ≤ charge y := by
  unfold charge Uniform2754.scale
  linarith only [h]

theorem joint {p l d v room : ℚ} (r : Prices p l d v)
    (w : Policy.within p l d v 101 room) : Fits room := by
  obtain ⟨pair,ordinary,deep,both⟩ := r
  obtain ⟨pool,mean,high⟩ := w
  have m := mono (tableFirst Policy.checkedMixed)
  have b := mono (tableDirect Policy.checkedMixed)
  rw [lowSplit] at m b
  have t := Tail2754.scaled
  rw [coreSplit] at t
  unfold charge Uniform2754.scale at pair ordinary deep both m b
  unfold Uniform2754.dust Uniform2754.scale at pool high
  unfold Uniform2754.scale at mean
  unfold Fits regularCost heavyCost charge External.reserve Uniform2754.scale
  refine ⟨?_,?_,?_⟩
  · linarith only [pool,pair,ordinary,deep,both,b,t]
  · linarith only [mean,pair,ordinary,m]
  · linarith only [high,deep,both,t]

theorem forecast (r : Prices 2510 3089 1136 86) : Fits (140833386/10^5) :=
  joint r Policy.checkedPrices.1

/-- Signed changes can offset each other, subject to both secondary limits. -/
theorem flexible {a b c e : ℚ} (r : Prices (2510+a) (3089+b) (1136+c) (86+e))
    (low : a+b ≤ 332225862/10^5) (high : c+e ≤ 1876999989999/10^9) :
    Fits (140833386/10^5-(a+b+c+e)) := by
  apply joint r
  obtain ⟨_,hm,hd⟩ := Policy.mixed Policy.checkedSizes17 Policy.checkedSizes18
    Policy.checkedValues17 Policy.checkedValues18
  have paid := Policy.directPrice.1
  have first := Policy.meanPrice
  unfold Policy.within Uniform2754.dust Uniform2754.pad
  unfold Uniform2754.scale at paid first ⊢
  refine ⟨?_,?_,?_⟩
  · linarith only [hd,paid]
  · linarith only [hm,first,low]
  · linarith only [high]

theorem half {a b c e : ℚ} (r : Prices (2510+a) (3089+b) (1136+c) (86+e))
    (ha : a ≤ 1760417325/10^7) (hb : b ≤ 1760417325/10^7)
    (hc : c ≤ 1760417325/10^7) (he : e ≤ 1760417325/10^7) :
    Fits (70416693/10^5) := by
  obtain ⟨t,m,h⟩ := flexible r (by linarith only [ha,hb]) (by linarith only [hc,he])
  exact ⟨by linarith only [t,ha,hb,hc,he],m,h⟩

theorem fallback (r : Prices 2706 3631 1676 86) : Fits (13033386/10^5) := by
  have h := flexible (a:=196) (b:=542) (c:=540) (e:=0)
    (by norm_num; exact r) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h
#print axioms forecast
#print axioms flexible
#print axioms half
#print axioms fallback
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754

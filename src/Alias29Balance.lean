import Alias29LiteralBridge
import Alias29CertPlan
import Alias29CostTight
import Alias29ContactsWaveBill
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
def pairedRate : RawRates := fun k n => occurrenceCost shallow k n
def deepRate : RawRates := fun k n => ∑ j : Fin 44, occurrenceCost (deepAt j.val) k n
def during (x : RawRates) : RawRates := fun k n => if n < edgeCut k then x k n else 0
def bothRate : RawRates := fun k n => pairedRate k n + occurrenceCost directHit k n
theorem lowSplit : tableCost repairRate = smallBill pairedRate + smallBill deepRate := by
  rw [smallSplit]
  exact tablePlus (fun k i => pairedRate k (i.val+1)) (fun k i => deepRate k (i.val+1))
theorem coreSplit : largeBill coreHeavy =
    largeBill (during bothRate) + largeBill (during deepRate) := by
  rw [←largePlus]
  congr 1
  funext k i
  simp only [coreHeavy,during,bothRate,pairedRate,deepRate,regularSplit,nonsimple]
  split <;> ring
def regFee (p l : ℚ) := p+l+1326751237/100000
def highFee (v d : ℚ) := v+d+168+2/10^10
theorem pricedBalance (h : CheckedTable) (cert : Certified candidatePlan) {p l v d : ℚ}
    (pair : smallBill pairedRate ≤ p/10^6)
    (deep : smallBill deepRate ≤ l/10^6)
    (both : largeBill (during bothRate) ≤ v/10^6)
    (rest : largeBill (during deepRate) ≤ d/10^6)
    (pool : p+l+v+d ≤ 896448762/100000)
    (hd : v+d ≤ 303199999/100000) (hm : p+l ≤ 11596) :
    External.Ledger actualLaw largeLaw (regFee p l) (highFee v d) := by
  apply priced h cert
  · unfold regFee highFee;linarith only [pool]
  · unfold highFee;linarith only [hd]
  · rw [lowSplit]
    linarith only [pair,deep,hm,tightMean.2]
  · rw [lowSplit]
    unfold regFee External.reserve
    linarith only [pair,deep,tightDirect.2]
  have high := reducedHeavy
  rw [coreSplit] at high
  unfold highFee
  linarith only [high,both,rest]
#print axioms pricedBalance
end
end Short2755.Primary.RootGame.Alias29.Reentry

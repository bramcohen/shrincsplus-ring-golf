import Uniform2754Remaining
import Uniform2754OrdinaryHistoryArrivalAll
import Uniform2754PairedLowWidthRun11DoneClosed2752
import Uniform2754PairedLowWidthRun12DoneClosed2752
import Uniform2754PairedLowWidthRun13DoneClosed2752
import Uniform2754PairedLowWidthRun14DoneClosed2752
import Uniform2754PairedLowWidthRun15DoneClosed2752
import Uniform2754PairedLowWidthRun18DoneClosed2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754
open Contacts Batch Uniform2754.PairedLow Uniform2754.PairedHigh Draw2754
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000

namespace ClosedHigh
theorem outstanding (l : ∀ q ∈ ([19, 20, 21, 22, 23, 24, 25, 26, 27] : List ℕ), ReplayBound q) : RaisedChecks := by
  intro q lo hi
  by_cases h7 : q=7
  · subst q; exact replay7
  by_cases h8 : q=8
  · subst q; exact replay8
  by_cases h9 : q=9
  · subst q; exact replay9
  by_cases h10 : q=10
  · subst q; exact replay10
  by_cases h11 : q=11
  · subst q; exact replay11
  by_cases h12 : q=12
  · subst q; exact replay12
  by_cases h13 : q=13
  · subst q; exact replay13
  by_cases h14 : q=14
  · subst q; exact replay14
  by_cases h15 : q=15
  · subst q; exact replay15
  by_cases h16 : q=16
  · subst q; exact replay16
  by_cases h17 : q=17
  · subst q; exact replay17
  by_cases h18 : q=18
  · subst q; exact replay18
  by_cases h28 : q=28
  · subst q; exact replay28
  apply l q
  simp only [List.mem_cons,List.not_mem_nil]
  omega

theorem limitedTotal (choose : Ordinary2754.Guide) (cut : ℕ) {z x y deep : ℚ} (hz : 1 ≤ z)
    (four : tableCost (Ordinary2754.limitedLayers (Ordinary2754.bucketComputed choose) cut z) ≤ x/10^6)
    (other : tableCost Ordinary2754.otherLayers ≤ y/10^6)
    (d : largeBill (during deepRate) ≤ deep/10^6)
    (l : ∀ q ∈ ([19, 20, 21, 22, 23, 24, 25, 26, 27] : List ℕ), ReplayBound q)
    (ordinaryLimit : x+y ≤ 4980) (deepLimit : deep ≤ 2731) :
    adjustedRegular + heavyCost + (538527079/10^5-151/138*(x+y+deep)) ≤ Draw2754.cap :=
  combinedScreened ⟨outstanding l,Ordinary2754.limitedPooled choose cut hz four other,d⟩
    ordinaryLimit deepLimit

theorem pooledLimit {ordinary deep : ℚ} (h : Screened ordinary deep)
    (ho : ordinary ≤ 4980) (hd : deep ≤ 2731) (sum : ordinary + deep ≤ 4921) :
    adjustedRegular + heavyCost + 69/100 ≤ Draw2754.cap := by
  have e := combinedScreened h ho hd
  linarith only [sum,e]

#print axioms limitedTotal
#print axioms pooledLimit
end ClosedHigh
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754

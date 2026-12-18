import Uniform2754PairedHighMediumComplete
import Uniform2754PairedHighComplete
import Uniform2754PairedHighBudget

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
open Contacts Batch Paired
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

theorem exactFour (h : Menu.Continuations true) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 83932266/10^6 :=
  (Menu.sufficient (Menu.localRows h) Menu.mediumDone wideDone).trans Menu.compare.2.1

theorem exactThree (h : Menu.Continuations false) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 106396021/10^6 :=
  (Menu.sufficient (Menu.localRows h) Menu.mediumDone wideDone).trans Menu.compare.2.2.2

theorem budgetFour (h : Budget.SliceChecks true) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 85100243/10^6 :=
  (Budget.sufficient (Budget.checkedRows h) (Budget.mediumEquiv Menu.mediumDone) wideDone).trans
    Budget.compare.2.1

theorem budgetThree (h : Budget.SliceChecks false) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 108521734/10^6 :=
  (Budget.sufficient (Budget.checkedRows h) (Budget.mediumEquiv Menu.mediumDone) wideDone).trans
    Budget.compare.2.2.2

theorem within86 (h : Budget.SliceChecks true) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 86 :=
  (budgetFour h).trans (by decide +kernel)

theorem within109 (h : Budget.SliceChecks false) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 109 :=
  (budgetThree h).trans (by decide +kernel)

#print axioms exactFour
#print axioms exactThree
#print axioms within86
#print axioms within109
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh

import Uniform2754Tail
import Alias29Balance
set_option autoImplicit false

/-! UNTESTED port of amine `Uniform2754LedgerCore` (+ the two constants of `Uniform2754MarginDefs`, amine-only).
2,754 numerals -> `Sheet` fields: scale 4379/4002, pad 99998/10^10, budget 22400, linCap 40000, heavyCap 3200.
No value invented: the 2,752 sheet is an argument.  The original `mono` was numeral-true (scale>0); here it
takes `0 ≤ S.scale`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2752
open Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

structure Sheet where
  scale : ℚ
  pad : ℚ
  budget : ℚ
  linCap : ℚ
  heavyCap : ℚ

def charge (S : Sheet) (x : ℚ) : ℚ := S.scale * (x * 10^6)

structure Prices (S : Sheet) (p l d v : ℚ) : Prop where
  paired : charge S (smallBill pairedRate) ≤ p
  ordinary : charge S (smallBill deepRate) ≤ l
  deep : charge S (largeBill (during deepRate)) ≤ d
  both : charge S (largeBill (during bothRate)) ≤ v

def regularCost (S : Sheet) : ℚ := charge S (actualGrid.sumFee Load.directFee + External.reserve)
def heavyCost (S : Sheet) : ℚ := charge S (actualHeavy.pooledCost + 2/10^16) + S.pad
def Fits (S : Sheet) (room : ℚ) : Prop :=
  regularCost S + heavyCost S + room ≤ S.budget ∧
  charge S (actualGrid.sumFee Load.linearFee) ≤ S.linCap ∧ heavyCost S ≤ S.heavyCap

theorem mono (S : Sheet) (hs : 0 ≤ S.scale) {x y : ℚ} (h : x ≤ y) : charge S x ≤ charge S y := by
  unfold charge
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) hs

#print axioms mono
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2752

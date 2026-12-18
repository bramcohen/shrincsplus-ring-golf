import TrioEarlyAverage
import TrioEarlyRow
import TrioEarlyStart
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
def fixCount (r : Bool) : ℕ := if r then 5 else 4
def input (q : ℕ) (r : Bool) :=
   stats lRates (q-fixCount r:ℕ) (fixCount r) (if r then 1 else 0)
def output (q : ℕ) (r b : Bool) :=
   stats rRates (q-fixCount r:ℕ) (fixCount r) (if r && b then 2 else 0)
def ls (r : Bool) : ℚ := if r then 4*64/2048 else 4
def ys (r : Bool) : ℚ := if r then 8*130/2048 else 8
def allowance (q : ℕ) (r b : Bool) : ℚ :=
  if r then
    if b then (if q=16 then 611 else if q=17 then 631 else 651)/100
    else (if q=16 then 360 else if q=17 then 376 else 393)/100
  else (if q=16 then 752 else if q=17 then 802 else 852)/100
def budget (q : ℕ) := 64 + (4*(allowance q false false+allowance q false true) +
      (q-4:ℕ)*(allowance q true false+allowance q true true))
theorem positive (q : ℕ) (r b : Bool) : 0 < allowance q r b := by
  unfold allowance
  split_ifs <;> norm_num
theorem tripleBudget {q : ℕ} (hq : q=16 ∨ q=17 ∨ q=18) :
    budget q ^ 2 ≤ capA q := by rcases hq with rfl|rfl|rfl <;> decide +kernel
theorem subBudget {q : ℕ} (hq : q=16 ∨ q=17 ∨ q=18) (r b : Bool) :
    major (output q r b) (input q r) (ls r) (ys r) ≤ allowance q r b ^ 2 := by
  rcases hq with rfl|rfl|rfl <;> cases r <;> cases b <;> decide +kernel
variable {q : ℕ} (D : Finset (Fin q)) (c : Fin q)
def rand := decide (c∉D)
theorem freeSize (hD : D.card=4) :
    (free D c).card=q-fixCount (rand D c) ∧ (free D c)ᶜ.card=fixCount (rand D c) := by
  by_cases h : c∈D
  · simp [free,card_compl,h,hD,rand,fixCount]
  simp [free,card_compl,h,hD,rand,fixCount]
  omega
#print axioms subBudget
end Early
end Window
end
end Short2755.Primary.TrioCross

import Uniform2754OutsideTripleUnified
import Uniform2754OutsideTripleEdgePrice
import Uniform2754OutsideTripleInteriorApply
import Uniform2754OutsideTriplePrefixTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch Repair
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

/-- Later requests exclude the first three assigned helpers. -/
def flatRates (i : Fin 28) (d : ℕ) : ℚ :=
  ((i.val+1-min d 3:ℕ):ℚ)/2047

def commonPrice (G : Fin 44 → Fin 3 → Fin 28 → Ticket → ℚ) :=
  ∑ j,tableCost (projected G (fun i => extraFactor (i.val+1) (flatRates i)) j)

/-- Signed slippage in the same unscaled millionths as outsideDelta.
The three price terms are not interchangeable. Layer zero is already paid.
Use this with independently verified history comparisons. -/
theorem ledger (price : Fin 44 → Rates)
    (h : ∀ j k i, Age.active j k i → Age.pays j k i (price j k i))
    {G : Fin 44 → Fin 3 → Fin 28 → Ticket → ℚ}
    (cells : ∀ j, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      Nonempty (CommonQuote j.val k (i.val+1) (flatRates i) (G j k i))) :
    (∑ j ∈ outsideFour,outsideDelta j) ≤
      (Age.subtotal price + commonPrice G + Edge.late) * 10^6 +
        9199/1000 - 223761/100 - rebate := by
  have q := Age.program price h
  have res : totalResidual ≤ commonPrice G + outsideEdge :=
    commonResidual flatRates (by intros;unfold flatRates;positivity) cells
  have e := Edge.edgeBound
  rw [signedOutside]
  rw [residualSplit] at res
  linarith only [q,res,e]

theorem ledgerRoom (price : Fin 44 → Rates)
    (h : ∀ j k i, Age.active j k i → Age.pays j k i (price j k i))
    {G : Fin 44 → Fin 3 → Fin 28 → Ticket → ℚ}
    (cells : ∀ j, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      Nonempty (CommonQuote j.val k (i.val+1) (flatRates i) (G j k i)))
    (paid : (Age.subtotal price + commonPrice G + Edge.late) * 10^6 ≤ 3052411/1000 + rebate) :
    (∑ j ∈ outsideFour,outsideDelta j) ≤ 824 := by
  linarith only [ledger price h cells,paid]

#print axioms ledgerRoom
#print axioms Window.Prefix.checked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

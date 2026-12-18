import Alias29CostLiteral
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000
structure LiteralProof (k : Fin 3) (i : Fin 28) : Prop where
  fits : baseFits (Event.width k) (i.val+1)
  values : Integer.finishAt (Event.width k) (i.val+1) 0 = (literal k.val i.val).1 ∧
           Integer.finishAt (Event.width k) (i.val+1) 16 = (literal k.val i.val).2
def CheckedTable := ∀ k i, LiteralProof k i
theorem checkedMean (h : CheckedTable) :
    tableCost (quoteFirst candidatePlan) ≤ tableCost (literalPrice true) := by
  apply tableMono
  intro k i
  have e := initialBill _ _ 0 (h k i).fits (by decide)
  rw [(h k i).values.1] at e
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e (by positivity : 0 ≤ (Event.width k:ℚ)^(i.val+1))) (Load.capPos k)
theorem checkedDirect (h : CheckedTable) :
    tableCost (quoteOwners candidatePlan) ≤ tableCost (literalPrice false) := by
  apply tableMono
  intro k i
  have e := initialBill _ _ 16 (h k i).fits (by decide)
  rw [(h k i).values.2] at e
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e (by positivity : 0 ≤ (Event.width k:ℚ)^(i.val+1))) (Load.capPos k)
theorem priced (h : CheckedTable) (cert : Certified candidatePlan) {a d : ℚ}
    (pool : a+d ≤ 22400) (hd : d ≤ 3200)
    (mean : tableCost repairRate + tableCost (literalPrice true) ≤ 40000/10^6)
    (reg : tableCost repairRate + tableCost (literalPrice false) + External.reserve ≤ a/10^6)
    (high : actualHeavy.pooledCost + 2/10^16 ≤ d/10^6) :
    External.Ledger actualLaw largeLaw a d :=
  assemble cert pool hd ((add_le_add le_rfl (checkedMean h)).trans mean)
    ((add_le_add (add_le_add le_rfl (checkedDirect h)) le_rfl).trans reg) high
#print axioms priced
end
end Short2755.Primary.RootGame.Alias29.Reentry

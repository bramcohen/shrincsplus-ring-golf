import Uniform2754ChainPhysicalInvoiceBudget
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000

def exactRows : Quote := fun j k i => occurrenceCost (deepAt j.val) k (i.val+1)
def tripleRows : Quote := fun j k i => occurrenceCost (shape j.val 3) k (i.val+1)
def otherRows : Quote := fun j k i => occurrenceCost (minor j.val) k (i.val+1) +
    occurrenceCost (long j.val) k (i.val+1)
def gapRows : Quote := fun j k i => occurrenceCost (gapAt j.val) k (i.val+1)

theorem exactValid : Valid exactRows := fun _ _ _ _ _ => le_rfl

theorem splitPrice (i : Fin 28) :
    cost exactRows i = cost tripleRows i + cost otherRows i + cost gapRows i := by
  unfold cost
  rw [←add_mul,←add_mul,←sum_add_distrib,←sum_add_distrib]
  apply congrArg (· * (10:ℚ)^6)
  apply sum_congr rfl
  intro j _
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [←mul_add,←mul_add]
  unfold served
  split
  · simp only [exactRows,tripleRows,otherRows,gapRows,deepSplit,restSplit,add_assoc]
  simp only [add_zero]

def totalCost (X : Quote) := ∑ i,cost X i

theorem splitTotal :
    totalCost exactRows = totalCost tripleRows + totalCost otherRows + totalCost gapRows := by
  unfold totalCost
  simp_rw [splitPrice,sum_add_distrib]

theorem physicalLow (p : Prices exactRows)
    (three : totalCost tripleRows ≤ p.three)
    (complete : totalCost otherRows ≤ p.complete)
    (incomplete : totalCost gapRows ≤ p.gap)
    (late : Edge.late * 10^6 ≤ p.late)
    (retained : (∑ i : Fin 26, retainedAt i) ≤ p.warm + p.terminal + 123/1000) :
    smallBill deepRate ≤ p.total / 10^6 := by
  refine p.low exactValid ?_ late retained
  change totalCost exactRows ≤ _
  rw [splitTotal]
  exact add_le_add (add_le_add three complete) incomplete

#print axioms physicalLow

/-- All five prices are unscaled. The high-load branch is accounted for separately. -/
structure Inputs (p : Prices exactRows) : Prop where
  three : totalCost tripleRows ≤ p.three
  complete : totalCost otherRows ≤ p.complete
  incomplete : totalCost gapRows ≤ p.gap
  late : Edge.late * 10^6 ≤ p.late
  retained : (∑ i : Fin 26, retainedAt i) ≤ p.warm + p.terminal + 123/1000

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

import Uniform2754OutsideTripleEdgePrice
import Uniform2754OutsideTripleInteriorCell
import Uniform2754ChainRimLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag
open Finset Contacts Batch
open Seam.PhysicalSum.Bands.Cohorts.ChainRim
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000

/-- Quote is the joint charge on each orientation, before commonPrice. -/
abbrev Quote := Fin 44 → Rates

def served (X : Quote) (j : Fin 44) : Rates := fun k i =>
  if inRange j ∧ 4 ≤ i.val+1 then X j k i else 0

def Valid (X : Quote) := ∀ (j : Fin 44), inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
    ordered j k i + occurrenceCost (rest j.val) k (i.val+1) ≤ X j k i

def cost (X : Quote) (i : Fin 28) : ℚ :=
  (∑ j, ∑ k, Load.commonPrice k i * served X j k i) * 10^6

private theorem ordered_zero_outside {j : Fin 44} (outside : ¬inRange j)
    (k : Fin 3) (i : Fin 28) : ordered j k i = 0 := by
  by_cases enough : 3 ≤ i.val+1 <;> simp [ordered, enough, outside]

theorem ordered_zero_small (j : Fin 44) (k : Fin 3) (i : Fin 28)
    (small : ¬4 ≤ i.val+1) : ordered j k i = 0 := by
  by_cases enough : 3 ≤ i.val+1
  · have loadThree : i = (2 : Fin 28) := Fin.ext (by change i.val = 2; omega)
    rw [loadThree]
    exact (Major.tripleZero j k).2
  · simp [ordered, enough]

theorem charge {X : Quote} (pay : Valid X) :
    totalOrdered + totalResidual ≤ (∑ j, tableCost (served X j)) + outsideEdge := by
  unfold totalOrdered totalResidual outsideEdge
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [←tablePlus,←tablePlus]
  apply tableMono
  intro k i
  by_cases inside : inRange j
  · have no : ¬edge j := by unfold inRange at inside;unfold edge;omega
    by_cases large : 4 ≤ i.val+1
    · simp only [residual,served,edgeRow,inside,large,no,false_and,if_false,
        if_true,true_and,if_neg (show ¬i.val+1 ≤ 2 by omega),add_zero]
      exact pay j inside k i large
    rw [ordered_zero_small j k i large]
    simp only [residual,served,edgeRow,inside,large,no,false_and,if_false,and_false,if_true,zero_add]
    split
    · exact le_rfl
    exact interiorTiny (inside.2.trans (by decide)) (by omega) k
  have edgeIff : edge j ↔ ¬Ordinary2754.covers j := by
    unfold edge Ordinary2754.covers; unfold inRange at inside; omega
  rw [ordered_zero_outside inside k i]
  by_cases small : i.val+1 ≤ 2
  · simp [residual,served,edgeRow,small,inside,show ¬3 ≤ i.val+1 by omega]
  simp [residual,served,edgeRow,remaining,inside,small,edgeIff,show 3 ≤ i.val+1 by omega]

theorem arrange (X : Quote) :
    (∑ j,tableCost (served X j))*10^6 = ∑ i,cost X i := by
  unfold cost tableCost
  rw [←sum_mul]
  congr 1
  rw [sum_comm (f:=fun i j => ∑ k, Load.commonPrice k i * served X j k i)]
  exact sum_congr rfl fun _ _ => sum_comm

/-- All prices in raw millionths. Small loads are discharged internally. -/
theorem combined {X : Quote} (pay : Valid X) {cap : Fin 28 → ℚ}
    (small : ∀ i : Fin 28, i.val+1 < 4 → 0 ≤ cap i)
    (checks : ∀ i : Fin 28, 4 ≤ i.val+1 → cost X i ≤ cap i)
    {L : ℚ} (late : Edge.late * 10^6 ≤ L) :
    (∑ j∈outsideFour,outsideDelta j) ≤
      (∑ i,cap i) + L + 9199/1000 - 223761/100 - rebate := by
  have c : (∑ j, tableCost (served X j))*10^6 ≤ ∑ i,cap i := by
    rw [arrange]
    apply sum_le_sum
    intro i _
    by_cases big : 4 ≤ i.val+1
    · exact checks i big
    simpa [cost,served,big] using small i (by omega)
  have z := charge pay
  rw [residualSplit] at z
  rw [signedOutside]
  linarith only [z,c,late,Edge.edgeBound]

theorem pool {X : Quote} (pay : Valid X) {cap : Fin 28 → ℚ}
    (small : ∀ i : Fin 28, i.val+1 < 4 → 0 ≤ cap i)
    (checks : ∀ i : Fin 28, 4 ≤ i.val+1 → cost X i ≤ cap i)
    {L : ℚ} (late : Edge.late * 10^6 ≤ L)
    {retained d1 : ℚ} (retain : (∑ i : Fin 26, retainedAt i) ≤ retained)
    (room : d1 + retained + (∑ i,cap i) + L + 9199/1000 - 223761/100 ≤ 40002297285/10^7) :
    d1 + (∑ i : Fin 26, retainedAt i) + (∑ j ∈ outsideFour, outsideDelta j) ≤ 40002297285/10^7 := by
  linarith only [combined pay small checks late,retain,room,rebate_nonneg]

#print axioms ordered_zero_outside
#print axioms ordered_zero_small
#print axioms charge
#print axioms pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag

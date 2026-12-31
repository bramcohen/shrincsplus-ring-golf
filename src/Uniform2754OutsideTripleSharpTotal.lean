import Uniform2754OutsideTripleAgeWord
import Uniform2754OutsideTripleHistoricalCoupling
import Uniform2754OutsideTripleHistoricalSwap
import Uniform2754OutsideTripleHistoricalWindows
import Uniform2754OutsideTripleMajorZones
import Uniform2754OutsideTripleSparseTwo
import Uniform2754OutsideTripleTensorPool
import Uniform2754OutsideTripleTensorPrice
import Uniform2754OutsideTripleSharpRoutes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
open Contacts Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000

def active (j : Fin 44) (k : Fin 3) (i : Fin 28) :=
  inRange j ∧ 5 ≤ k.val+j.val ∧ 4 ≤ i.val+1

theorem inactive {j : Fin 44} {k : Fin 3} {i : Fin 28} (h : ¬ active j k i) :
    ordered j k i = 0 := by
  by_cases e : i.val+1=3
  · have eq : i=2 := by apply Fin.ext; change i.val=2; omega
    rw [eq]
    exact (Major.tripleZero j k).2
  rw [ordered_eq,orderedRoutes]
  split
  · rw [if_neg (fun u => h ⟨u.1,u.2,by omega⟩)]
  rfl

/-- A history is indexed jointly by the assignment and the direction tapes.
The class inequality is on actual rank-integrated mass. -/
def pays (j : Fin 44) (k : Fin 3) (i : Fin 28) (cost : ℚ) :=
  ∃ (m : ℕ) (X : Type) (hist : Names (i.val+1) → Routes (i.val+1) → Fin m)
      (bill : Fin m → Package (i.val+1) X),
    (∀ h,piece k j.val hist h ≤ (bill h).before) ∧
    Load.unitCap k * (∑ h,(bill h).after) ≤ cost

def subtotal (price : Fin 44 → Rates) :=
  ∑ j,tableCost (fun k i => if active j k i then price j k i else 0)

theorem program (price : Fin 44 → Rates)
    (h : ∀ j k i,active j k i → pays j k i (price j k i)) :
    totalOrdered ≤ subtotal price := by
  unfold totalOrdered subtotal
  apply sum_le_sum
  intro j _
  apply tableMono
  intro k i
  split
  · rename_i a
    obtain ⟨m,X,hist,bill,cover,cost⟩ := h j k i a
    exact (orderedCell k j a.1 i (le_trans (by decide : 3 ≤ 4) a.2.2) hist bill cover).trans cost
  rename_i b
  exact (inactive b).le

theorem fromProgram (price : Fin 44 → Rates)
    (h : ∀ j k i,active j k i → pays j k i (price j k i))
    {y z : ℚ} (res : totalResidual * 10^6 ≤ y) (reb : z ≤ rebate)
    (fits : (∑ i : Fin 26,retainedAt i) + subtotal price * 10^6 + y - z ≤ 467218678/10^5) :
    smallBill deepRate ≤ (467218678/10^5)/10^6 := by
  rw [pooledRoutes,←refund_eq,←routeTotals.1,←routeTotals.2]
  linarith only [program price h,res,reb,fits]

#print axioms fromProgram
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age

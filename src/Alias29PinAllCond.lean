import Alias29PinAllMoment
import Alias29ContactsMixCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts PhysicalRanks Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 7600
variable {H : Type} [Fintype H]
def heads (e : H → Bool) := (univ.filter fun j => e j=true).card
def edges (e : H → Bool) := (univ.filter fun j => ¬e j=true).card
theorem splitType (e : H → Bool) (f : Bool → ℚ) :
    (∏ j, f (e j)) = f true^heads e * f false^edges e := by
  rw [←prod_filter_mul_prod_filter_not univ (fun j => e j=true)]
  unfold heads edges
  rw [←prod_const,←prod_const]
  congr 1
  · exact prod_congr rfl fun j hj => congrArg f (mem_filter.mp hj).2
  exact prod_congr rfl fun j hj => congrArg f (Bool.eq_false_iff.mpr (mem_filter.mp hj).2)
theorem jointCond (e : H → Bool) : jointPrice e = firstCond (heads e) (edges e) := by
  rw [jointPrice,←onePack (0 : Site),singlePrice,firstCond]
  apply sum_congr rfl
  intro i _
  apply congrArg
  apply sum_congr rfl
  intro m _
  simp only [onePrice]
  exact congrArg (fun v : ℚ => Masks.sign m * v)
    (splitType e (fun d => PhysicalRanks.price (oneKey i m) (home d) (away d)))
#print axioms jointCond
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial

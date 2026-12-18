import Alias29PinAllMatrix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
set_option maxHeartbeats 6000000
def C8 : ℚ →+* Series8 where
  toFun := entry8 0
  map_one' := rfl
  map_zero' := AddMonoidAlgebra.single_zero _
  map_add' := AddMonoidAlgebra.single_add _
  map_mul' a b := by
    rw [entry8,entry8,entry8,AddMonoidAlgebra.single_mul_single,zero_add]
def tagD8 := entry8 (0,1,0) 1
def tagM8 := entry8 (0,0,1) 1
def tagS8 := entry8 (1,0,0) 1
def carry8 (f : Run → ℚ) (t : Series8) := C8 (partA8 f) + C8 (partB8 f)*t
def incoming8 (f : Run → ℚ) (t : Series8) := C8 (partX8 f) + C8 (partY8 f)*t
def centralSeries8 (f g : Run → ℚ) := carry8 f (carry8 g (1+tagD8))
def fresh8 (f g : Run → ℚ) :=
  incoming8 f (carry8 g (1+tagD8)) + incoming8 g (1+tagD8) + tagM8 + tagS8
theorem linear8 (c : Bool) (p : ℚ) (f g : Run → ℚ) :
    matrix8 c p f g = if c then centralSeries8 f g else 1+C8 p*fresh8 f g := by
  have h (x : ℚ) : C8 x=entry8 0 x := rfl
  cases c <;>
    simp [matrix8,centralSeries8,fresh8,carry8,incoming8,h,tagD8,tagM8,tagS8,entry8,
      mul_add,add_mul,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_add,
      AddMonoidAlgebra.one_def] <;> ac_rfl
#print axioms linear8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial

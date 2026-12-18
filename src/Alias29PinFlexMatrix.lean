import Alias29PinFlexLeg
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
def matrix8 (c : Bool) (P : Bool → ℚ) (f g : Run → ℚ) : Series8 :=
  let p := P true
  let a := partA8 f
  let b := partB8 f
  let x := partX8 f
  let y := partY8 f
  let u := partA8 g + partB8 g
  let w := partX8 g + partY8 g
  if c then entry8 0 (P false*a+P false*b*u) + entry8 (0,1,0) (P false*b*partB8 g)
  else entry8 0 (P false+p*x+p*y*u+p*w) + entry8 (0,1,0) (p*y*partB8 g+p*partY8 g) +
       entry8 (1,0,0) p + entry8 (0,0,1) p
theorem matrixEq8 (c : Bool) (P : Bool → ℚ) (f g : Run → ℚ) (hf : f .dark=1) (hg : g .dark=1) :
    legSeries8 c P f g = matrix8 c P f g := by
  cases c <;>
    simp [legSeries8,matrix8,entry8,partA8,partB8,partX8,partY8,legs8,still4,new4,thru4,
      exits4,exponent8,hf,hg,mul_add,add_mul,AddMonoidAlgebra.single_add] <;> ac_rfl
theorem linear8 (c : Bool) (P : Bool → ℚ) (f g : Run → ℚ) :
    matrix8 c P f g = if c then C8 (P false)*centralSeries8 f g else C8 (P false)+C8 (P true)*fresh8 f g := by
  have h (x : ℚ) : C8 x=entry8 0 x := rfl
  cases c <;>
    simp [matrix8,centralSeries8,fresh8,carry8,incoming8,h,tagD8,tagM8,tagS8,entry8,
      mul_add,add_mul,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_add,
      AddMonoidAlgebra.one_def] <;> ac_rfl
#print axioms linear8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex

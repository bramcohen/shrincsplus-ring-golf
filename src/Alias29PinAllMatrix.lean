import Alias29PinAllJoin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
def partA8 (f : Run → ℚ) := (still4.map f).sum
def partB8 (f : Run → ℚ) := f (.initial 4)
def partX8 (f : Run → ℚ) := (new4.map f).sum
def partY8 (f : Run → ℚ) := (thru4.map f).sum
def entry8 (d : Degree8) (q : ℚ) : Series8 := AddMonoidAlgebra.single d q
def matrix8 (c : Bool) (p : ℚ) (f g : Run → ℚ) : Series8 :=
  let a := partA8 f
  let b := partB8 f
  let x := partX8 f
  let y := partY8 f
  let u := partA8 g + partB8 g
  let w := partX8 g + partY8 g
  if c then entry8 0 (a+b*u) + entry8 (0,1,0) (b*partB8 g)
  else entry8 0 (1+p*x+p*y*u+p*w) + entry8 (0,1,0) (p*y*partB8 g+p*partY8 g) +
       entry8 (1,0,0) p + entry8 (0,0,1) p
theorem matrixEq8 (c : Bool) (p : ℚ) (f g : Run → ℚ) (hf : f .dark=1) (hg : g .dark=1) :
    legSeries8 c p f g = matrix8 c p f g := by
  cases c <;>
    simp [legSeries8,matrix8,entry8,partA8,partB8,partX8,partY8,legs8,still4,new4,thru4,
      exits4,exponent8,hf,hg,mul_add,add_mul,AddMonoidAlgebra.single_add] <;> ac_rfl
theorem dark8 (B : Finset (Fin 8)) (a : Rank8 9) (b : Rank8 10) :
    firstFee8 B a .dark=1 ∧ secondFee8 B b .dark=1 := by
  constructor <;> simp [firstFee8,secondFee8,halfBits8,Run.first8,Run.finalBit8,rowTest8,lastTest8,
    Masks.ind,wordTest8,Run.atSlot,Event.bid]
  · let na : Nonempty (Rank8 9) := ⟨⟨0,(Paths.limits _).1⟩⟩
    exact avgConst (A:=Rank8 9) 1
  · let nb : Nonempty (Rank8 10) := ⟨⟨0,(Paths.limits _).1⟩⟩
    exact avgConst (A:=Rank8 10) 1
#print axioms matrixEq8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial

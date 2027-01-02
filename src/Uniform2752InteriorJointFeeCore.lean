import Uniform2752InteriorJointGather

/-! Shared lightweight fee definitions for dated joint payment. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Uniform2752InteriorBandMatrix Uniform2752InteriorBandValue
noncomputable section
set_option autoImplicit false

def mk : Uniform2752InteriorBandMatrix.Consts := ⟨2^88,16,32,3963617280⟩

def localFee (den n h : ℕ) (m : Bool) (xs : List (ℕ × Entry)) :=
  fees den h m ((xs.filter fun p => p.1 == n).map Prod.snd)

def matrixCap (M : MatIn) := M.slots.foldl (fun p s => p * max mk.cost s.fee) 1

end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated

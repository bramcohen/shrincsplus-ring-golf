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

def addPair (p q : Pair) : Pair := ⟨p.left+q.left,p.right+q.right⟩

def sumPairs {α : Type} (f : α → Pair) : List α → Pair
  | [] => ⟨0,0⟩
  | x::xs => addPair (f x) (sumPairs f xs)

private theorem feeAppend (den h : ℕ) (m : Bool) (xs ys : List Entry) :
    fees den h m (xs ++ ys) = plus (fees den h m xs) (fees den h m ys) := by
  induction xs with
  | nil => cases e : fees den h m ys <;> simp [fees,plus,e]
  | cons x xs ih =>
    rw [List.cons_append,fees,fees den h m (x::xs),ih]
    split
    · exact (Gather.plusAssoc ..).symm
    · rfl

theorem localAppend (den n h : ℕ) (m : Bool) (xs ys : List (ℕ × Entry)) :
    localFee den n h m (xs ++ ys) =
      plus (localFee den n h m xs) (localFee den n h m ys) := by
  simp only [localFee,List.filter_append,List.map_append,feeAppend]

#print axioms localAppend

end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated

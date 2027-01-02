import Uniform2752InteriorJointTailPayment

/-! JointTailEmit2752. -/
namespace Uniform2752InteriorBandCore.Exact
open Uniform2752InteriorBandMatrix Short2755.Primary.RootGame.Alias29.Paths
set_option autoImplicit false
noncomputable section
theorem zipTake (v : List Nat) (n : Nat) :
    (v.take n).zipIdx = (List.range (min n v.length)).map (fun h => (v.getD h 0,h)) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_zipIdx,List.length_take] at hi
  have lt : i < v.length := by omega
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
#print axioms zipTake

def tailWeight (K : Consts) (T : TailIn) (M : MaskIn) (c m h : Nat) :=
  K.mass / tailDiv K T c m (forced M) * (tailPoly M c m).getD h 0 * K.ratio^(h-T.l)

def emitted (K : Consts) (T : TailIn) (M : MaskIn) (c m h : Nat) : Option TailRow :=
  let d := c+m+forced M-h
  if (tailPoly M c m).getD h 0 ≠ 0 ∧ d ≤ T.hi then
    some (min c T.k,min h T.l,if T.lo = 0 ∨ T.lo < d then 1 else 0,
      [(m,tailWeight K T M c m h)])
  else none

theorem emitCell (K : Consts) (T : TailIn) (M : MaskIn) (c m : Nat) :
    tailCell K T (forced M) c m (tailPoly M c m) =
      if T.k ≤ c ∨ K.small ≤ m then
        (List.range (min (T.after+1) (tailPoly M c m).length)).filterMap (emitted K T M c m)
      else [] := by
  unfold tailCell
  dsimp only
  rw [zipTake,List.filterMap_map]
  rfl

theorem emitTail (K : Consts) (T : TailIn) (M : MaskIn)
    (s : T.support = M.support) (f : T.force = M.force) :
    tail K T =
      (List.range (min (T.before+1) 29)).flatMap fun c =>
        (List.range (if M.support ≠ 0 then 15 - forced M else 1)).flatMap fun m =>
          tailCell K T (forced M) c m (tailPoly M c m) := by
  rw [tailRows]
  unfold flatTail
  rw [s,f]
  rfl

theorem silentTail (M : MaskIn) (b c m h cap : Nat) (hf : M.force ≤ 4)
    (side : Nat → Bool) (price : Nat → Nat) (le : ∀ i, price i ≤ cap)
    (zero : (tailPoly M c m).getD h 0 = 0) :
    let sums := sideSum h (population M b c m) side price
    sums false 0 + sums true 0 = 0 := by
  have e := bothSides h (population M b c m) side price 0 cap le
  unfold population at e
  rw [tailLaw M b c m h hf,zero,Nat.mul_zero,Nat.zero_mul] at e
  exact Nat.eq_zero_of_le_zero e

#print axioms emitCell
#print axioms emitTail
#print axioms silentTail
end
end Uniform2752InteriorBandCore.Exact

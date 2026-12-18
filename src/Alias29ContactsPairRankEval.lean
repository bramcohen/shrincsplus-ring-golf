import Alias29ContactsPairProjectFast
import Alias29ContactsPairRankSlots
import Alias29ContactsPairRankMenu
import Alias29ContactsPairRankMask
import Alias29ContactsPairRankReserved
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 11500

variable (u b k : ℕ) (n : Bool → ℕ) (v : Bool) (t : Quad) (R : ℕ)
def slotRate (i : Fin 4) :=
  if i.val<starts u b then 0 else offAmount b v t R i
def bandRateAt (a : Bool) :=
  if a then slotRate u b v t R 2 + slotRate u b v t R 3
  else slotRate u b v t R 0 + slotRate u b v t R 1
def ask (m : Masks.Mask) (i : Fin 4) :=
  if m i then
    (if i.val<starts u b then 0 else 128*radix b * (16*radix b+offAmount b v t R i))
  else 2
def manualTerm (m : Masks.Mask) :=
  (n true).descFactorial (roleCount m true) * (n false).descFactorial (roleCount m false) *
    (centerDigits b t R ^ k *
      (bandRateAt u b v t R true ^ (n true-roleCount m true) *
        bandRateAt u b v t R false ^ (n false-roleCount m false))) *
    (ask u b v t R m 0*(ask u b v t R m 1*(ask u b v t R m 2*ask u b v t R m 3)))

theorem manualEq (m : Mask) (h : ∀ i,t i≤cap b+1) :
    codeTerm u b k n m v t R = manualTerm u b k n v t R (masksEquiv m) := by
  have y (i : Fin 4) : (∑ x, seat u b m v t R i x) = ask u b v t R (masksEquiv m) i := by
    rw [seatDigitsEq _ _ _ _ _ h]
    simp [ask,masksEquiv,forceDigit,offAmountEq _ _ _ _ h]
  have z (a : Bool) : bandDigits u b v t R a = bandRateAt u b v t R a := by
    simp only [bandDigits,bandRateAt,slotRate,selectedDigit,offAmountEq _ _ _ _ h]
  simp only [codeTerm,fees,room,roleCountEq,y,bandDigitsEq,centerDigitsEq _ _ _ _ _ h,z,
    Fintype.prod_bool,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,manualTerm]
  rfl

def rankEval (m d : Masks.Mask) :=
  projectTotal b fun x y z w =>
    let a : Quad := ![x,y,z,w]
    signProduct d (markSlot b a) * manualTerm u b k n v a R m

theorem rankEvalEq (m d : Mask) :
    integralCode u b k n m v d R = rankEval u b k n v R (masksEquiv m) (masksEquiv d) := by
  unfold integralCode rankEval
  apply projectBounded b (fun t x => orientInt d x * codeTerm u b k n m v t R)
  intro s h
  have w : (![s 0,s 1,s 2,s 3] : Quad) = s := by funext i;fin_cases i <;> rfl
  simp only [w,signProductEq,manualEq u b k n v s R m h]
#print axioms rankEvalEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

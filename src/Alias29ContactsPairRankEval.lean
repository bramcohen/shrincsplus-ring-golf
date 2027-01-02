import Alias29ContactsPairProjectFast
import Alias29ContactsPairRankSlots
import Alias29ContactsPairRankMenu
import Alias29ContactsPairFreeRank
import Alias29ContactsPairRankReserved
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 11500
section
def roleCount (m : Masks.Mask) (a : Bool) :=
  if a then (if m 2 then 2 else 0)+(if m 3 then 2 else 0)
  else (if m 0 then 2 else 0)+(if m 1 then 2 else 0)
theorem roleCountEq (m : Mask) (a : Bool) :
    demand (hue (m:=m)) a = roleCount (masksEquiv m) a := by
  let f (i : Fin 4) := if side i=a then (2:ℕ) else 0
  have z : demand (hue (m:=m)) a = ∑ i : ↥m, f i.val := by
    rw [demand,card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool,hue,f]
    by_cases l : side i.val=a <;> simp [l]
  have w : (∑ i : ↥m, f i.val) = ∑ i : Fin 4, if i∈m then f i else 0 := by
    conv_rhs => rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    exact (sum_subtype m (fun i => Iff.rfl) f).symm
  rw [z,w]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  cases a <;> norm_num [roleCount,f,side,masksEquiv] <;> rfl

def signAxis (w x : Bool) : ℤ := if w then if x then 1 else 0 else if x then -1 else 1
def signProduct (d x : Masks.Mask) :=
  signAxis (d 0) (x 0) * (signAxis (d 1) (x 1) *
    (signAxis (d 2) (x 2) * signAxis (d 3) (x 3)))
theorem signProductEq (d : Mask) (x : Masks.Mask) :
    orientInt d x = signProduct (masksEquiv d) x := by
  simp [orientInt,signProduct,masksEquiv,Fin.prod_univ_succ,signAxis]
#print axioms roleCountEq
end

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

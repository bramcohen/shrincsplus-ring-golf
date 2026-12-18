import Uniform2754ChainRepairSlotInt
import Uniform2754ChainRepairTake
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Integers
open Paths _root_.Alias29 _root_.Alias29.CDF

open Fees Visits
abbrev Index := Σ _ : ℕ,ℕ
def factorialRate := Fees.scale ^ 4

def descendInt (s q z b r : ℕ) : List (Fin 4) → ℕ → ℕ → ℕ → ℕ
  | [],_,j,l => if j=b ∧ l=r then 1 else 0
  | d::ds,a,j,l =>
    if b<j ∨ r<l ∨ j+2*(ds.length+1)<b then 0
    else FastRows.acc (fun t => FastRows.acc
      (fun i => coef s q z d a t i * descendInt s q z b r ds (a+t) (j+t) (l+i)) (t+1)) 3

theorem descendEq (s q z : ℕ) (x : Index) (ds : List (Fin 4)) (a j l : ℕ) :
    Fees.transfer (simpleRates s q z) (pointMass x) ds a j l =
    (descendInt s q z x.1 x.2 ds a j l:ℚ)/(Fees.scale:ℚ)^ds.length := by
  induction ds generalizing a j l with
  | nil =>
    simp [Fees.transfer,pointMass,descendInt]
  | cons d ds ih =>
    rw [Fees.transfer,descendInt]
    split
    · rename_i e
      have h : Fees.transfer (simpleRates s q z) (pointMass x) (d::ds) a j l =
          Fees.transfer (simpleRates s q z) (fun _ _ => 0) (d::ds) a j l := by
        apply transferOn
        intro b z i w
        simp only [List.length_cons] at z
        exact if_neg (by omega)
      rw [←Fees.transfer,h,Nat.cast_zero,zero_div]
      generalize d::ds = xs
      clear ih e h
      induction xs generalizing a j l with
      | nil => rfl
      | cons p ps u => simp [Fees.transfer,u]
    simp only [accFast,acc_eq,coefEq,ih,List.length_cons,Nat.cast_sum,
      Nat.cast_mul,div_mul_div_comm,pow_succ',sum_div]

def slots (m : ℕ) := ([0,1,2,3] : List (Fin 4)).filter (Visits.bits m)
theorem slotsEq (M : Set4) : slots (Integers.tag M)=holesFor M := by
  have e : Visits.bits (Integers.tag M)=Visits.flag M := by
    unfold Integers.tag
    rw [←flagged,Equiv.apply_symm_apply]
  rw [slots,e]
  rfl

def factor (s q z a m b r : ℕ) :=
  descendInt s q z b r (slots m) a 0 0 * Fees.scale^(4-(slots m).length)

theorem scalePositive : 0<Fees.scale := pow_pos resolutionPos _

theorem factorEq (s q z a : ℕ) (M : Set4) (x : Index) :
    tensor (simpleRates s q z) a M x =
    (factor s q z a (Integers.tag M) x.1 x.2:ℚ)/factorialRate := by
  have l : (holesFor M).length ≤ 4 := List.length_filter_le ..
  rw [tensor,descendEq,factor,slotsEq,factorialRate]
  have pos : (0:ℚ)<Fees.scale := by exact_mod_cast scalePositive
  push_cast
  have e : (Fees.scale:ℚ)^4=(Fees.scale:ℚ)^(holesFor M).length*(Fees.scale:ℚ)^(4-(holesFor M).length) :=
    by rw [←pow_add,Nat.add_sub_of_le l]
  rw [e,mul_div_mul_right _ _ (by positivity)]
#print axioms factorEq

end Integers
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


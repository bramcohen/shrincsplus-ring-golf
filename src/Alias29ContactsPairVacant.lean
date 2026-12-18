import Alias29ContactsPairRollMix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10700

variable (u b : ℕ) (f : Fin 4 → Bool) (g : Status) (p : Option Bool)
  (v : Bool) (R : ℕ)

theorem fullCount (r : Choice) : oneCount b r (fun _ => cap b+1) = radix b := by
  have z := countValue b (fun _ => cap b+1) r (fun _ => le_rfl)
  simp only [Masks.ind,offerBound,if_true,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at z
  exact_mod_cast z

def openBooth (l : Role) :=
  ((offers g u b f l).map (fun r => rawNum g p v r * stayNum r R)).sum

theorem vacantBooth (l : Role) :
    booth u b f g p v (fun _ => cap b+1) R l =
      radix b * openBooth u b f g p v R l := by
  unfold booth openBooth
  generalize offers g u b f l = L
  induction L with
  | nil => simp
  | cons r t ih =>
    simp only [List.map_cons,List.sum_cons,ih,sliceNum,fullCount]
    ring

variable (m : Mask)
def openSeat (i : Fin 4) (x : Bool) := if i∈m then
  ∏ o : Bool, openBooth u b (stencil b (fun _ => x)) .pending (some (side i)) v R (some (i,o))
  else 1

theorem vacantPair :
    (∏ i, ∑ x, seat u b m v (fun _ => cap b+1) R i x) =
    radix b^(2*m.card) * ∏ i, ∑ x, openSeat u b v R m i x := by
  have z (i : Fin 4) (x : Bool) :
      seat u b m v (fun _ => cap b+1) R i x =
        (if i∈m then (radix b)^2 else 1)*openSeat u b v R m i x := by
    by_cases h : i∈m
    · simp only [seat,openSeat,h,if_true,vacantBooth,prod_mul_distrib,prod_const,card_univ,
        Fintype.card_bool]
    simp [seat,openSeat,h]
  simp only [z,←mul_sum]
  rw [prod_mul_distrib,←prod_filter,filter_mem_eq_inter,univ_inter,prod_const,pow_mul]
#print axioms vacantPair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

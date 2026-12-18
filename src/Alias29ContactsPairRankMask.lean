import Alias29ContactsPairFreeRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 10800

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
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

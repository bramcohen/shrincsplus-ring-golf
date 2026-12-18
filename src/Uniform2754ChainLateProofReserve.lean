import Uniform2754ChainLateProofWindows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

structure Reserve (v : Population k n j x) where
  fee : Fin n → ℚ
  one : ∀ i, 1 ≤ fee i

variable {v : Population k n j x} (r : Reserve v)

def Reserve.net (i : Fin n) := v.base i / r.fee i
def Reserve.cost := ∏ i, r.fee i

theorem Reserve.netLE (i : Fin n) : r.net i ≤ v.base i := by
  have nn : 0 ≤ v.base i := by unfold Population.base datedRate; split_ifs <;> positivity
  exact div_le_self nn (r.one i)

def Reserve.fits (p : Profile) := ∃ e : Equiv.Perm (Fin n), ∀ a, r.net a ≤ p.rate (e a).val

theorem Reserve.price {p : Profile} (fits : r.fits p) (d : ℕ) :
    v.price d ≤ probability (history v.H) * r.cost * 2 * p.quote k n j d := by
  obtain ⟨e,h⟩ := fits
  have nn : 0 ≤ degreeScale k.val (j+1) := le_trans zero_le_one (le_max_left ..)
  have fnn (i : Fin n) : 0 ≤ r.fee i := zero_le_one.trans (r.one i)
  let u := fun a => p.rate (e a).val / 2048 * degreeScale k.val (j+1)
  have un (i : Fin n) : 0 ≤ u i := by
    unfold u Profile.rate
    split_ifs <;> positivity
  have le (i : Fin n) : v.unit i ≤ r.fee i * u i := by
    have g := (div_le_iff₀ (zero_lt_one.trans_le (r.one i))).mp (h i)
    unfold Population.unit u
    refine (mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ degreeScale k.val (j+1)/2048)).trans_eq ?_
    ring
  have comp : orderedCost univ v.unit d ≤ r.cost * orderedCost univ u d := by
    unfold orderedCost subsetCost
    rw [mul_left_comm r.cost ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    refine (prod_le_prod (fun a _ => v.rateNN a) (fun a _ => le a)).trans ?_
    rw [prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right
      (prod_le_prod_of_subset_of_one_le (subset_univ _) (fun a _ => fnn a) (fun a _ _ => r.one a))
      (prod_nonneg fun a _ => un a)
  have val : orderedCost univ u d = p.quote k n j d := by
    unfold u Profile.quote
    rw [scaleProd,p.permuted]
  rw [val] at comp
  unfold Population.price
  refine (mul_le_mul_of_nonneg_left comp (mul_nonneg (probNN _) (by norm_num))).trans_eq ?_
  ring
#print axioms Reserve.price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full

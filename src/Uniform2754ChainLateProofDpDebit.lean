import Uniform2754ChainLateProofDpPrevious
import Uniform2754ChainLateProofDpReserve

/-! Charge the return factor at the restart where it is used. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {p : Profile} {x : Ticket} {y : Bucket n} {z : Trace n j}
variable (k : Fin 3) (x : Ticket) (y : Bucket n) (z : Trace n j)

def debitAt (t : ℕ) (i : Fin n) :=
  debit z i (fun u => returnPart k x y z u i) t

theorem debit_raw {s : Finset (Fin n)} (h : realizes k x y p z s)
    {i : Fin n} {t : ℕ} (m : startsAt z i t) :
    debitAt k x y z t i = rawFactor k x (y i) j (previous z i t) := by
  unfold debitAt debit
  by_cases pos : 0 < previous z i t
  · rw [if_pos ⟨m,pos⟩]
    have e : previous z i t - 1 + 1 = previous z i t := by omega
    have seen := (previous_spec z i t).2.1
    have lt := previous_before_end z i m
    dsimp only
    rw [return_fee k x y z h (by rwa [e]) (by rwa [e]),e]
  · rw [if_neg (fun g => pos g.2),rawFactor,if_pos (.inl (by omega))]

theorem return_one (t : ℕ) (i : Fin n) : 1 ≤ returnPart k x y z t i := by
  unfold returnPart datedFee rawFactor
  split_ifs <;> norm_num

theorem debit_one (t : ℕ) (i : Fin n) : 1 ≤ debitAt k x y z t i := by
  unfold debitAt debit
  split
  · exact return_one k x y z _ _
  · exact le_rfl

theorem debit_product :
    (∏ t ∈ range (j+1), ∏ i, debitAt k x y z t i) ≤
    ∏ t ∈ range (j+1), ∏ i, returnPart k x y z t i := by
  rw [prod_comm,prod_comm (s:=range (j+1))]
  exact prod_le_prod (fun i _ => prod_nonneg fun t _ => zero_le_one.trans (debit_one k x y z t i))
    (fun i _ => debit_le z i _ (fun t => return_one k x y z t i))

theorem debit_cost (hn : 0 < n) (long : 12 ≤ j) (hj : j < 44) (p : Profile) :
    cost k p x y z ≤
      (∏ d ∈ range (j+1), daily k x y z d / ∏ i, debitAt k x y z d i) *
      ∑ A ∈ maskSet k p x y z, rankPrice j A := by
  have pos : 0 < ∏ d ∈ range (j+1), ∏ i, debitAt k x y z d i :=
    prod_pos fun d _ => prod_pos fun i _ => lt_of_lt_of_le zero_lt_one (debit_one k x y z d i)
  have nn : 0 ≤ ∑ A ∈ maskSet k p x y z, rankPrice j A := by
    apply sum_nonneg
    intro A _
    rw [rankPrice,←checksPrice A hj]
    exact probNN _
  have h := reserved_cost k x y z hn long hj p
  rw [prod_div_distrib,div_mul_eq_mul_div]
  refine le_trans ((le_div_iff₀ (pos.trans_le (debit_product k x y z))).mpr h) ?_
  exact div_le_div_of_nonneg_left
    (mul_nonneg (prod_nonneg fun t _ => daily_nonneg k x y z t) nn) pos (debit_product k x y z)

#print axioms debit_raw
#print axioms debit_cost
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full

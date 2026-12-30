import HeavyJointPrices2752
import HeavyTail2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
namespace JointPrice
variable {n : ℕ} {k : Fin 3} {p : Fin 44} {x : Ticket}
open Reentry.Uniform2754.HighSource.LateCount

def priceTail (p : Fin 44) (n : ℕ) (z : Key) :=
  (∑ d ∈ Icc 11 n, ((templates (span p.val) d).card : ℚ) * (2 * z.2.coeff n d)) *
    leafFactor n (p.val+1)

theorem late_degree (k : Fin 3) (hn : 0 < n) (lo : 36 ≤ p.val) (d : ℕ) :
    avg (fun x => ∑ H ∈ regions k hn p.isLt x, (representative k hn p.isLt x H).price d) ≤
      ∑ z ∈ cells n, mass k hn p.isLt z * (2 * z.2.coeff n d) := by
  refine collect k hn p.isLt _ (fun z => 2 * z.2.coeff n d) ?_
  intro x H mem
  let v := representative k hn p.isLt x H
  have rep : Reentry.Uniform2754.HighSource.history v.H = H := (represents k hn p.isLt x mem).1
  have h := Reserve.price _ (exactSnapshot v).rates d
  rw [Profile.quote,scale_one k _ lo p.isLt,one_pow,mul_one,rep,mul_assoc _ (2:ℚ)] at h
  exact h

theorem history_tail (k : Fin 3) (hn : 0 < n) (lo : 36 ≤ p.val) :
    lastTail k p hn ≤ ∑ z ∈ cells n, mass k hn p.isLt z * priceTail p n z := by
  unfold lastTail priceTail
  simp only [← mul_assoc]
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold leafFactor; positivity)
  rw [meanSum]
  simp only [mul_sum]
  rw [sum_comm (s:=cells n)]
  refine sum_le_sum fun d _ => ?_
  unfold lastPrice
  rw [avgTimes]
  refine (mul_le_mul_of_nonneg_left (late_degree k hn lo d) (by positivity :
    0 ≤ ((templates (span p.val) d).card:ℚ))).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

#print axioms late_degree
#print axioms history_tail
end JointPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

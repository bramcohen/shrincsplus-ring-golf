import Uniform2754HighEndpointWeightedMoments
import Uniform2754ChainLateProofReserveMass

/-! A role carries its multiplicity in roleG. The population price used
by the funded census already includes a factor of two. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
namespace Billing
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

theorem role_upper (k : Fin 3) (e j : ℕ) (hj : j < 44) (d : ℕ) :
    Load.unitCap k * avg (fun x =>
      ∑ a ∈ regions k (Nat.succ_pos e) hj x,
        probability (history (representative k (Nat.succ_pos e) hj x a).H) *
          orderedCost univ (representative k (Nat.succ_pos e) hj x a).unit d) ≤
      moments k (e+1) j d := by
  have hn := Nat.succ_pos e
  rw [moment_eq k e j hj d]
  have f := fromFunded (regions k hn hj) (representative k hn hj)
    (fun x a => leave _ (exactSnapshot (representative k hn hj x a)).keep)
    (regionLabel k hn hj) (grid (e+1)) (census k hn hj)
    (fun x a _ => inGrid _) (fun x a _ => (exactSnapshot _).rates) ?_ d
  · have eq : (fun x => ∑ a ∈ regions k hn hj x,
        probability (history (representative k hn hj x a).H) *
          orderedCost univ (representative k hn hj x a).unit d) =
        fun x => (1/2 : ℚ) * ∑ a ∈ regions k hn hj x, (representative k hn hj x a).price d := by
      funext x
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      unfold Population.price
      ring
    rw [eq,avgTimes]
    linarith only [f]
  · intro p _
    apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
    apply avgMono
    intro x
    apply sum_le_sum
    intro a ha
    rw [(represents k hn hj x (mem_filter.mp ha).1).1]
    exact le_rfl

#print axioms role_upper
end Billing
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

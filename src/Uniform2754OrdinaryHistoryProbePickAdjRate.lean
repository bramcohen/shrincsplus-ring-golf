import Uniform2754OrdinaryHistoryProbePickAdjAges
import Uniform2754OrdinaryHistoryAge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Signed

open Paired Paired.History2754Arrival
variable {H : Type} [DecidableEq H] {u b : ℕ} {g : H → Status}


open Reentry.Partial Reentry.Partial.Flex
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated

theorem radBill (r n : ℕ) :
    firstCharge r n n ≤ if r=1 then 2 else if r=2 then 4 else 8 := by
  unfold firstCharge
  split
  · exact Nat.zero_le _
  by_cases e : r=1
  · subst r
    simp only [if_true,minimumAge]
    exact Nat.pow_le_pow_right (by decide : 0<2) (show 11-max n 10 ≤ 1 by omega)
  by_cases f : r=2
  · subst r
    simp only [if_true,minimumAge,if_neg e]
    exact Nat.pow_le_pow_right (by decide : 0<2) (show 11-max n 9 ≤ 2 by omega)
  simp only [minimumAge,if_neg e,if_neg f]
  exact Nat.pow_le_pow_right (by decide : 0<2) (show 11-max n 8 ≤ 3 by omega)

theorem releaseBound {a i r t : ℕ} {m : Bool} (ok : r=1 ∨ r=2 ∨ r=4)
    (direct : m=true → r≠4) :
    ageRate b t (.released a i r m) ≤
      (if r=2 ∧ m=true then (4:ℚ) else 2)/2048 := by
  have g := radBill r (t-(4*a+i+1))
  unfold ageRate
  dsimp only
  rcases ok with rfl|rfl|rfl <;> cases m <;>
    first
    | exact (direct rfl rfl).elim
    | norm_num [prepaid] at g ⊢
      have h := Nat.cast_le (α:=ℚ) |>.mpr g
      push_cast at h
      linarith only [h]

theorem normalBound {a i r t : ℕ} {m : Bool} (ok : r=1 ∨ r=2 ∨ r=4)
    (old : 4*a+i+1+11 ≤ t) :
    ageRate b t (.released a i r m) ≤ 1/2048 := by
  rw [ageMature old]
  rcases ok with rfl|rfl|rfl <;> cases m <;> norm_num [prepaid]

theorem idleWeight (a i r : ℕ) (m : Bool) :
    basicWeight (.released a i r m) 1 true =
      (if 4*a+i+1+11 ≤ 36 then (1:ℚ)/2048 else 1/256) := by
  simp only [basicWeight,if_true,Flex.assigned,Status.live,Bool.false_eq_true,if_false,
    one_mul,density,endUnits]
  split <;> norm_num

#print axioms releaseBound
#print axioms normalBound
#print axioms idleWeight
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

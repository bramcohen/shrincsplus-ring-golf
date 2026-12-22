import Uniform2754CompleteLevel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

def levelWeight (k : ℕ) (p : Rolling.Census) := (k.factorial : ℚ) / divisor p

theorem weight_next (k : ℕ) (p : Rolling.Census) (l : Lane) (hl : l ∈ occupiedStates) :
    levelWeight k p =
      levelWeight (k+1) (bump l p) * amount (bump l p) l / (k+1 : ℚ) := by
  have pos := divisor_pos (bump l p)
  rw [divisor_bump p l hl] at pos
  have a : 0 < amount (bump l p) l := Nat.pos_of_mul_pos_right pos
  have b := divisor_pos p
  simp only [levelWeight,Nat.factorial_succ,divisor_bump p l hl,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem sum_bumped (k : ℕ) (T : Rolling.Table) (l : Lane) (hl : l ∈ occupiedStates) :
    (∑ p ∈ level k, levelWeight k p * T (bump l p)) =
      ∑ p ∈ level (k+1), levelWeight (k+1) p * amount p l / (k+1 : ℚ) * T p := by
  let F := fun p => levelWeight (k+1) p * amount p l / (k+1 : ℚ) * T p
  calc
    _ = ∑ q ∈ (level k).image (bump l), F q := by
      rw [sum_image (bumpInj l).injOn]
      exact sum_congr rfl fun p _ => congrArg (· * T (bump l p)) (weight_next k p l hl)
    _ = _ := by
      refine sum_subset ?_ ?_
      · intro q hq
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
        rw [memLevel,bumped _ _ hl,(memLevel _ _).mp hp]
      intro p hp he
      have e : amount p l = 0 := Classical.byContradiction fun ne => he (fromLevel hp hl ne)
      simp [F,e]

#print axioms sum_bumped

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

import Alias29ContactsPairBare
import Alias29ContactsPairBareAsk
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000

theorem feeFact (C f g s : ℕ) :
    f * g * (C * s) = C * (if f=0 then 0 else if s=0 then 0 else f*g*s) := by
  by_cases y : f=0
  · simp [y]
  by_cases z : s=0
  · simp [z]
  rw [if_neg y,if_neg z]
  ring
variable (u b k d e : ℕ) (wide v : Bool) (R : ℕ)
def award (m : Mask) :=
  if wide then openMix u b k m v R d else openLocal u b k (lanes e (d-e)) m v R

theorem awardEq (x : Masks.Mask) :
    award u b k d e wide v R (fromBits x) =
    (15+R)^k * PairLite.Bare.charge (starts u b) d e wide v R (x 0) (x 1) (x 2) (x 3) := by
  have z : 2*(fromBits x).card = roleCount x true + roleCount x false := by
    rw [←demandSum,roleCountEq,roleCountEq,fromBits,Equiv.apply_symm_apply]
  have y : masksEquiv (fromBits x) = x := masksEquiv.apply_symm_apply _
  cases wide
  · simp only [award,Bool.false_eq_true,if_false,openLocal,room,fees,Fintype.prod_bool,
      lanes,if_true,roleCountEq,y,bandBase,askGroupEq,askGroup]
    rw [feeFact]
    simp only [PairLite.Bare.charge,Bool.false_eq_true,if_false,fallLite]
    rfl
  simp only [award,if_true,openMix,z,bandBase,askGroupEq,askGroup,y]
  rw [feeFact]
  simp only [PairLite.Bare.charge,if_true,fallLite]
  rfl
#print axioms awardEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank

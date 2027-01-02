import Alias29ContactsPairBare
import Alias29ContactsPairBareAsk
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 11200
section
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

variable (u b k d e : ℕ) (wide i o : Bool) (tag : Fin 3) (R : ℕ)
def blank (x a c r : Bool) :=
  let f := fun v => PairLite.Bare.charge (starts u b) d e wide v R x a c r
  if x || a || c || r then (if tag.val=2 then f false + f true else 0)
  else if tag.val=0 then 8*f true else if tag.val=1 then 4*(f false-f true) else 0
theorem blankEq (a c r : Bool) :
    lineItem (fromBits ![i,a,c,r])
      (award u b k d e wide false R (fromBits ![i,a,c,r]))
      (award u b k d e wide true R (fromBits ![i,a,c,r])) tag =
      (15+R)^k * blank u b d e wide tag R i a c r := by
  rw [awardEq,awardEq,lineScale,simpleLineEq]
  unfold simpleLine blank
  fin_cases tag <;> rfl

theorem claimEq :
    vacantEval u b k d e wide i o tag R =
      PairLite.Bare.run (starts u b) k d e wide R i tag.val := by
  let F := fun (m _ : Mask) => lineItem m
    (award u b k d e wide false R m) (award u b k d e wide true R m) tag
  apply Eq.trans (splitPending i o F)
  simp only [F,blankEq,trio,PairLite.Bare.run,PairLite.Bare.claim,mul_add]
  rfl
#print axioms claimEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank

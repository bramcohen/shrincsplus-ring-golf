import Alias29ContactsPairBareCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11200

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

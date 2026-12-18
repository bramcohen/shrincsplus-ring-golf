import Uniform2754ImagesSupplyRoot
import Uniform2754ImagesLocalPrice
namespace Uniform2754.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
variable (w : Width) (p : Place) (x : Bases) (r : Request) (a : Table)
def onDemand :=
  let l := directList w p x a (levels w) 0
  let u := directList w p x a (levels w) 1
  online p r a (capAt w (levels w)) (Stream.pull l u)
def workFrom (k : ℕ) :=
  k + demands w p x a (levels w) 0 ((k+1)/2) + demands w p x a (levels w) 1 (k/2)
def measuredVisit (n k : ℕ) (failed : Bool) (hn : n ≤ 722181) : Visit w where
  base := full _ (fixed_unique w)
  below := limited w (workFrom w p x a k)
  offers := indices n hn
  distinct := indices_once _ _
  replay := if failed then none else (indices n hn).getLast?
  accepted := by intro i u;split at u <;> simp_all
def onlineVisit : Visit w × Bool :=
  match onDemand w p x r a with
  | none => (capVisit w,true)
  | some (v,d) =>
    if b : v.1 ≤ 722181 then (measuredVisit w p x a v.1 d.position v.2 b,v.2)
    else (capVisit w,true)

theorem onlineVisitGood (h : Draw) (e : ¬exception w p x h) :
    onlineVisit w p x r (packets h) =
      (meter w p x r (packets h),(physicalOutcome w p x r (packets h)).2) := by
  obtain ⟨m,g,q⟩ := online_ok w p x r h e
  rw [onlineVisit,onDemand]
  rw [g]
  dsimp only
  rw [dif_pos (countFits ..),q]
  rfl
#print axioms onlineVisitGood
end
end Uniform2754.Calls.Wire.Opening

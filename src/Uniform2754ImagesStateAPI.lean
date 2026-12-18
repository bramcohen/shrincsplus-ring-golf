import Uniform2754ImagesStatePolicy
namespace Uniform2754.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 6500
variable (w : Width) (p : Place) (x : Table → Bases) (r : Table → Request) (t : Table)
def statefulVisit := (stateAt w p x r t).1
def statefulFail := (stateAt w p x r t).2
theorem statefulBase : (statefulVisit w p x r t).base.calls.length = cost (fixed w) := by
  unfold statefulVisit stateAt stateVisit
  split
  · exact full_len _ (fixed_unique _)
  · split <;> exact full_len _ (fixed_unique _)
theorem statefulGood (h : Draw) (e : ¬exception w p (x (packets h)) h) :
    statefulVisit w p x r (packets h) = chargeAt w p x r (packets h) ∧
    statefulFail w p x r (packets h) = failAt w p x r (packets h) := by
  have q := (new_exception w p (x (packets h)) (fun _ => 0) h).not.mpr e
  simp only [statefulVisit,statefulFail,stateAt,chargeAt,failAt,restrictPackets,stateVisitGood _ _ _ _ _ q,and_self]
#print axioms statefulBase
#print axioms statefulGood
end
end Uniform2754.Calls.Wire.Opening

import Uniform2754ImagesOnlinePrice
namespace Uniform2754.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 6500
variable (w : Width) (p : Place) (x : Table → Bases) (r : Table → Request) (t : Table)
def liveVisit := (onlineAt w p x r t).1
def liveFail := (onlineAt w p x r t).2
theorem liveBase : (liveVisit w p x r t).base.calls.length = cost (fixed w) := by
  unfold liveVisit onlineAt onlineVisit
  split
  · exact full_len _ (fixed_unique _)
  · split <;> exact full_len _ (fixed_unique _)
theorem liveGood (h : Draw) (e : ¬exception w p (x (packets h)) h) :
    liveVisit w p x r (packets h) = chargeAt w p x r (packets h) ∧
    liveFail w p x r (packets h) = failAt w p x r (packets h) := by
  have q := (new_exception w p (x (packets h)) (fun _ => 0) h).not.mpr e
  simp only [liveVisit,liveFail,onlineAt,chargeAt,failAt,restrictPackets,onlineVisitGood _ _ _ _ _ q,and_self]
#print axioms liveBase
#print axioms liveGood
end
end Uniform2754.Calls.Wire.Opening

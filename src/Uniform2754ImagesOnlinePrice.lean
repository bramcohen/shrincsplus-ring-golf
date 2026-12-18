import Uniform2754ImagesOnlineVisit
namespace Uniform2754.Calls.Wire.Opening
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
variable (w : Width) (p : Place) (x : Table → Bases) (r : Table → Request)

def onlineAt (t : Table) := onlineVisit w p (x t) (r t) (relevant w p t)
theorem onlineLaw (hx : Unread w p x) (hr : Unread w p r) :
    Physical w p x r (fun _ => 1) (fun t => (onlineAt w p x r t).1)
      (fun t => (onlineAt w p x r t).2) where
  nonneg _ := zero_le_one
  stable _ _ _ := rfl
  base := hx
  request := hr
  work h m ok := by
    have e := (new_exception w p (x (packets h)) (fun _ => 0) h).not.mpr ok
    rw [onlineAt,restrictPackets,onlineVisitGood _ _ _ _ _ e]
    exact (localLaw w p x r hx hr).work h m ok
  loss h m ok := by
    have e := (new_exception w p (x (packets h)) (fun _ => 0) h).not.mpr ok
    rw [onlineAt,restrictPackets,onlineVisitGood _ _ _ _ _ e]
    exact (localLaw w p x r hx hr).loss h m ok

theorem onlinePrice (hx : Unread w p x) (hr : Unread w p r)
    (extra : Table → ℕ) (he : ∀ t, extra t ≤ Sharp.allowance)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upperStages u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 t, payment (onlineAt w p x r t).1 (extra t) (onlineAt w p x r t).2 s u) ≤
      (Sharp.charge w u : ℝ) := by
  simpa using (onlineLaw w p x r hx hr).sharp extra (fun t _ => he t) hs hc hu
#print axioms onlinePrice
end
end Uniform2754.Calls.Wire.Opening

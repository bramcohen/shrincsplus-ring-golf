import Uniform2754ImagesStateRoot
import Uniform2754ImagesOnlineAPI
namespace Uniform2754.Calls.Wire.Opening
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
variable (w : Width) (p : Place) (x : Bases) (r : Request) (a : Table)
def stateVisit : Visit w × Bool :=
  match streamed w p x r a with
  | none => (capVisit w,true)
  | some (v,d) =>
    if b : v.1 ≤ 722181 then (measuredVisit w p x a v.1 d.position v.2 b,v.2)
    else (capVisit w,true)

theorem stateVisitGood (h : Draw) (e : ¬exception w p x h) :
    stateVisit w p x r (packets h) =
      (meter w p x r (packets h),(physicalOutcome w p x r (packets h)).2) := by
  obtain ⟨m,g,q⟩ := streamedGood w p x r h e
  rw [stateVisit]
  rw [g]
  dsimp only
  rw [dif_pos (countFits ..),q]
  rfl
#print axioms stateVisitGood
variable (w : Width) (p : Place) (x : Table → Bases) (r : Table → Request)

def stateAt (t : Table) := stateVisit w p (x t) (r t) (relevant w p t)
theorem stateLaw (hx : Unread w p x) (hr : Unread w p r) :
    Physical w p x r (fun _ => 1) (fun t => (stateAt w p x r t).1)
      (fun t => (stateAt w p x r t).2) where
  nonneg _ := zero_le_one
  stable _ _ _ := rfl
  base := hx
  request := hr
  work h m ok := by
    have e := (new_exception w p (x (packets h)) (fun _ => 0) h).not.mpr ok
    rw [stateAt,restrictPackets,stateVisitGood _ _ _ _ _ e]
    exact (localLaw w p x r hx hr).work h m ok
  loss h m ok := by
    have e := (new_exception w p (x (packets h)) (fun _ => 0) h).not.mpr ok
    rw [stateAt,restrictPackets,stateVisitGood _ _ _ _ _ e]
    exact (localLaw w p x r hx hr).loss h m ok

theorem statePrice (hx : Unread w p x) (hr : Unread w p r)
    (extra : Table → ℕ) (he : ∀ t, extra t ≤ Sharp.allowance)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upperStages u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 t, payment (stateAt w p x r t).1 (extra t) (stateAt w p x r t).2 s u) ≤
      (Sharp.charge w u : ℝ) := by
  simpa using (stateLaw w p x r hx hr).sharp extra (fun t _ => he t) hs hc hu
#print axioms statePrice
end
end Uniform2754.Calls.Wire.Opening

import Uniform2754ImagesMeterPrice
namespace Uniform2754.Calls.Wire.Opening
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 680000
set_option maxRecDepth 6000
open scoped Classical
variable (w : Width) (p : Place)
def relevant (t : Table) := packets (newDraw w p (fun _ => 0) (zeroFill t))
theorem localized {t u : Table} (eq : ∀ i, searchAt w p (physical i) → t i = u i) :
    relevant w p t = relevant w p u := by
  funext i
  change (if searchAt w p (physical i) then t i else 0) =
    if searchAt w p (physical i) then u i else 0
  split
  · exact eq _ ‹_›
  · rfl

variable (x : Table → Bases) (r : Table → Request)
def chargeAt (t : Table) := meter w p (x t) (r t) (relevant w p t)
def failAt (t : Table) := (physicalOutcome w p (x t) (r t) (relevant w p t)).2
theorem restrictPackets (h : Draw) :
    relevant w p (packets h) = packets (newDraw w p (fun _ => 0) h) := rfl

theorem localLaw (hx : Unread w p x) (hr : Unread w p r) :
    Physical w p x r (fun _ => 1) (chargeAt w p x r) (failAt w p x r) where
  nonneg _ := zero_le_one
  stable _ _ _ := rfl
  base := hx
  request := hr
  work h _ ok := by
    have e := (new_exception w p (x (packets h)) (fun _ => 0) h).not.mpr ok
    rw [chargeAt,meterExact,restrictPackets,←exactCharge _ _ _ _ e]
    simp only [examined,new_tape,le_refl]
  loss h _ ok := by
    have e := (new_exception w p (x (packets h)) (fun _ => 0) h).not.mpr ok
    rw [failAt,restrictPackets,←identical _ _ _ _ _ e,new_tape,rejected]
    exact id

theorem localPrice (hx : Unread w p x) (hr : Unread w p r)
    (extra : Table → ℕ) (he : ∀ t, extra t ≤ Sharp.allowance)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upperStages u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 t, payment (chargeAt w p x r t) (extra t) (failAt w p x r t) s u) ≤
      (Sharp.charge w u : ℝ) := by
  simpa using (localLaw w p x r hx hr).sharp extra (fun t _ => he t) hs hc hu
#print axioms localPrice
end
end Uniform2754.Calls.Wire.Opening

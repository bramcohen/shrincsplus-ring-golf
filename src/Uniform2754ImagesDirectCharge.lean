import Uniform2754ImagesOffers
import Uniform2754CallsSharpPackets
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 820000
set_option maxRecDepth 6000
variable (w : Width) (p : Place) (x : Table → Bases) (r : Table → Request)
  (mass : Table → ℝ) (v : Table → Visit w)

def physicalFailure (t : Table) := (physicalOutcome w p (x t) (r t) t).2
def physicalWork (t : Table) :=
  (stopped w p x r t).below.calls.length + (physicalOutcome w p (x t) (r t) t).1

theorem actualPrice (h : Draw) (ok : ¬exception w p (x (packets h)) h) :
    physicalWork w p x r (packets h) = (examined w p (x (packets h)) (r (packets h)) h).work := by
  have a := stopped_eq w p (x (packets h)) (r (packets h)) (h:=h) (g:=zeroFill (packets h)) rfl ok
  rw [physicalWork,stopped,←a.1,←identical _ _ _ _ h ok]
  simp only [Visit.work,examined,prefixVisit,indices_len]

theorem physicalLaw (hn : ∀ t, 0 ≤ mass t) (hm : Unread w p mass)
    (hx : Unread w p x) (hr : Unread w p r)
    (work : ∀ t, mass t ≠ 0 → (v t).work ≤ physicalWork w p x r t) :
    Physical w p x r mass v (physicalFailure w p x r) where
  nonneg := hn
  stable := hm
  base := hx
  request := hr
  work h hh ok := (work _ hh).trans (actualPrice w p x r h ok).le
  loss h _ ok := by rw [physicalFailure,←identical _ _ _ _ h ok];exact id

theorem physicalPrice (hn : ∀ t, 0 ≤ mass t) (hm : Unread w p mass)
    (hx : Unread w p x) (hr : Unread w p r)
    (work : ∀ t, mass t ≠ 0 → (v t).work ≤ physicalWork w p x r t)
    (extra : Table → ℕ) (he : ∀ t, mass t ≠ 0 → extra t ≤ Sharp.allowance)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upperStages u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 t, mass t * payment (v t) (extra t) (physicalFailure w p x r t) s u) ≤
      (𝔼 t, mass t) * (Sharp.charge w u : ℝ) :=
  (physicalLaw w p x r mass v hn hm hx hr work).sharp extra he hs hc hu
#print axioms physicalPrice
end
end Uniform2754.Calls.Wire.Opening

import Uniform2754TransportQueueSiteFallback
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 550
variable {K S : Type} (w : Layout K) (a : K → Accepted) (u : Setup K S)
 (T U : Table) (base : Base) (j : Location) (s : State)
def Full (j : Location) (s : State) := everywhere.issued j s
structure Transfer (T U : Table) (base : Base) (j : Location) (s : State) : Prop where
 step : ∀ r ∈ Full j s,
  let cell := (⟨packet base (fallback T base) r,
   by cases r <;> first | exact Wire.Ring.bound _ | exact Wire.Root.bound _⟩ : Cell)
  publicValue r (label (U cell)) = publicValue r (label (T cell))
namespace Transfer
variable {T U base j s} (h : Transfer T U base j s)
include h
def offerValue (T : Table) (base : Base) (j : Location) (p : Half × Half) :=
 let r := Wire.Root.mk j.1 j.2
  (encode ((everywhere.hchain T base j false).atDegree 0 p.1))
  (encode ((everywhere.hchain T base j true).atDegree 0 p.2))
 truncate (label (T ⟨r.packet,r.bound⟩))
end Transfer
end
end Uniform2754.Menu.Transport.QueueSite.Layout

import Uniform2754TransportQueueSiteBaseHistory
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
variable {K : Type} (a c : K → Accepted) (y : K × Coord → Label)
structure MatchSlots (a c : K → Accepted) : Prop where
 low : ∀ k, (c k).low = (a k).low
 sel : ∀ k, (c k).chosen = (a k).chosen
 loss : ∀ k, SameLoss (a k) (c k)
 leaf : ∀ k b p, p ∈ ((a k).low b).examined →
  ((a k).halves b).atDegree 0 p = ((c k).halves b).atDegree 0 p
variable (m : MatchSlots a c)
include m
variable (w : Layout K) (s t : Setup K Tape)
omit m in
end
end Uniform2754.Menu.Transport.QueueSite.Layout

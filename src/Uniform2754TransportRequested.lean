import Uniform2754TransportOwner
import Uniform2754TransportQueueSiteRead
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {K S : Type} [Fintype K] [DecidableEq K]
variable (w : Layout K) (a : K → Accepted) (u : Setup K S)
theorem covered
  (valid : ∀ r ∈ w.requests a u (original (w.build a u)), w.legitimate a r)
  (askedAll : ∀ p, examined a p → w.read p ∈ w.requests a u (original (w.build a u))) :
  ∀ j, w.addr a j ∈ ((w.build a u).trace (original (w.build a u))).2 := by
 intro j
 let x := original (w.build a u)
 have hx := ((w.build a u).clean x).mpr (admitted _)
 have hp := chosen_examined a j
 apply logs u.ctrl ((w.build a u).keys x) ((w.build a u).visible x) _ u.fuel u.start []
  (Or.inr (askedAll _ hp))
 intro i hi
 rw [List.nil_append] at hi
 exact w.isolated u hx hp (valid i hi)
end
end Uniform2754.Menu.Transport.QueueSite.Layout

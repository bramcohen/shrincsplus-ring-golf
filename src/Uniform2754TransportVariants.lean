import Uniform2754TransportOwner
import Uniform2754TransportQueueSiteRead
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 550
variable {K S Ω : Type} [Fintype K] [DecidableEq K]
variable (w : Layout K) (a : K → Accepted) (u : Setup K S)
def change (f : Read Half → Label) : Setup K S := {u with fixed := f}
def logAt (f : Read Half → Label) :=
 ((w.build a (change u f)).trace (original (w.build a (change u f)))).2
variable [Fintype Ω] (f : Ω → Read Half → Label)
 (covers : ∀ b j, w.addr a j ∈ w.logAt a u (f b) )
 (different : ∀ b c, b ≠ c → ∃ r ∈ w.logAt a u (f b),
   r ∈ w.logAt a u (f c) ∧ (∀ j, w.addr a j ≠ r) ∧ f b r ≠ f c r)
include different in
include different in
end
end Uniform2754.Menu.Transport.QueueSite.Layout

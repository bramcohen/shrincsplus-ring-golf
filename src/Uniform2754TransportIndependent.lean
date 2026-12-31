import Uniform2754TransportExternal
import Uniform2754TransportQueueSiteBaseHistory
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
def LocalKey (k : Cell) :=
 (∃ r : Wire.Ring, r.packet = k.val) ∨ (∃ r : Wire.Root, r.packet = k.val)
section Count
variable {K V : Type} [Fintype K] [DecidableEq K] [Fintype V]
def splice (D : K → Prop) (x y : K → V) := fun k => if D k then x k else y k
end Count
variable {K S : Type} [Fintype K] [DecidableEq K] (w : Layout K) (a : K → Accepted)
 (u : Setup K S)
omit [Fintype K] [DecidableEq K] in
end
end Uniform2754.Menu.Transport.QueueSite.Layout

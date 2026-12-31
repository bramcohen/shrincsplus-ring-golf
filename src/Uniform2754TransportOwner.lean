import Uniform2754TransportSum
import Uniform2754TransportQueueSiteWire
namespace Uniform2754.Menu.Transport
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
variable {D I S : Type} [Fintype D] [DecidableEq D]
def original (t : Prefix D I S) (i : D) :=
 (t.marks i).a.val (t.marks i).d (t.marks i).a.selected
namespace QueueSite.Layout
variable {K : Type} [Fintype K] [DecidableEq K]
variable (w : Layout K) (a : K → Accepted) (u : Setup K S)
end QueueSite.Layout
end
end Uniform2754.Menu.Transport

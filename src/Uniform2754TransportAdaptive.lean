import Uniform2754TransportQueueSiteLaw
import Uniform2754TransportVariants
import Uniform2754TransportQueueSiteAnswers
import Uniform2754TransportQueueSiteSearch
import Uniform2754TransportQueueSiteTrial
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 550
variable {K : Type} (w : Layout K) (base : Base) (T : Table)
def delivered (k : K) (v : Half × Half) : Label :=
 let key := Wire.Root.mk (w.pos k) (w.owner k)
  (encode ((w.hchain T base k false).atDegree 0 v.1))
  (encode ((w.hchain T base k true).atDegree 0 v.2))
 truncate (label (T ⟨key.packet,key.bound⟩))
structure Decision where
 stop : State → List Label → Bool
 choose : State → List Label → Half × Half
 fuel : ℕ
variable [Fintype K] [DecidableEq K] (p : K → Policy)
 (h : w.Won T base p) (s : Schedule w (w.winners T base p h))
 (fallback : Field → Half → Label)
variable (d : K → Decision)
end
end Uniform2754.Menu.Transport.QueueSite.Layout

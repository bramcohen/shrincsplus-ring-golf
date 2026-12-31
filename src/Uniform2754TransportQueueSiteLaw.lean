import Uniform2754TransportQueueSiteTrial
import Uniform2754TransportVariants
import Uniform2754TransportQueueSiteAnswers
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K : Type} [Fintype K] (w : Layout K) (T : Table) (base : Base)
 (p : K → Policy) (h : w.Won T base p) (s : Schedule w (w.winners T base p h))
 (fallback : Field → Half → Label)
def study := s.setup base fallback (w.answers T base p h s fallback)
variable [DecidableEq K]
end
end Uniform2754.Menu.Transport.QueueSite.Layout

import Uniform2754TransportQueueSiteRepeat
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K : Type} [Fintype K] [DecidableEq K] (w : Layout K) (T : Table) (base : Base)
 (p : K → Policy) (h : w.Won T base p) (s : Schedule w (w.winners T base p h))
def runSetup := w.study T base p h s (fallback T base)
def failed (fs : List (Visit w)) := fs.map (fun f => f.stopped T base)
omit [Fintype K] [DecidableEq K] in
omit [Fintype K] [DecidableEq K] in
end
end Uniform2754.Menu.Transport.QueueSite.Layout

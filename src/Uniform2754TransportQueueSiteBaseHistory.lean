import Uniform2754TransportSwap
import Uniform2754TransportQueueSiteCombined
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K) (b c : Base) (T : Table)
 (d : Driver K A) {z : A} {n : ℕ} {out : Cursor K A} {choose : A → K → Half × Half}
 (g : w.Complete b T d z n out choose) (again : List K) (fs : List (Visit w))
def menus (g : w.Complete b T d z n out choose) :=
 accepted (w.winners T b _ (w.projected_win b T d g))
def summary (g : w.Complete b T d z n out choose) (again : List K) (fs : List (Visit w)) :=
 w.runSetup T b _ (w.projected_win b T d g) (w.history b T d g again fs)
def historyPart (g : w.Complete b T d z n out choose) (again : List K) (fs : List (Visit w))
    (x : K × Coord → Label) :=
 w.part (w.menus b T d g) (w.summary b T d g again fs) x
def historyEvent (g : w.Complete b T d z n out choose) (again : List K) (fs : List (Visit w)) :=
 w.event (w.menus b T d g) (w.summary b T d g again fs)
end
end Uniform2754.Menu.Transport.QueueSite.Layout

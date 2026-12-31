import Uniform2754TransportChronology
import Uniform2754TransportQueueSiteCombined
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option exponentiation.threshold 550
variable {K A : Type} [Fintype K] [DecidableEq K]
 (w : Layout K) (base : Base) (T : Table) (d : Driver K A)
 {z : A} {n : ℕ} {out : Cursor K A} {choose : A → K → Half × Half}
 (g : w.Complete base T d z n out choose)
 (again : List K) (fs : List (Visit w))
def transcript :=
 w.chronology out ++ again.flatMap (fun k => w.issued k (out.queues k)) ++
  fs.flatMap (fun f => f.prefixReads T base)
def history (g : w.Complete base T d z n out choose) (again : List K) (fs : List (Visit w)) :
    Schedule w (w.winners T base _ (w.projected_win base T d g)) where
 again := again
 loss := w.failed T base fs
 reads := w.transcript base T (out:=out) again fs
 order := by
  have perm := (w.timeline base T d g).order
  have eq : w.batch (w.winners T base _ (w.projected_win base T d g)) =
    (fun k => w.issued k (out.queues k)) := by
   funext k
   exact congrArg (w.issued k) (w.projected base T d g k)
  have ordered : (w.chronology out).Perm
    ((Finset.univ : Finset K).toList.flatMap (fun k => w.issued k (out.queues k))) := by
   simpa only [timeline,script,List.append_nil,List.flatMap_nil,eq] using perm
  simp only [transcript,script,eq,List.flatMap_append,failed,List.flatMap_map]
  have e : (fun f : Visit w => (f.stopped T base).reads w) =
    (fun f => f.prefixReads T base) := funext fun f => f.exact_reads T base
  rw [e]
  exact (ordered.append_right _).append_right _
end
end Uniform2754.Menu.Transport.QueueSite.Layout

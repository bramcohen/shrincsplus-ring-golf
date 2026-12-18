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

set_option linter.constructorNameAsVariable false in
theorem history_law {x : K × Coord → Label}
    (hx : x ∈ box (w.reference T base _ (w.projected_win base T d g)
      (w.history base T d g again fs) (fallback T base)).t.excluded) :
    let p := w.policies base T d g
    let h := w.projected_win base T d g
    let a := accepted (w.winners T base p h)
    let u := w.runSetup T base p h (w.history base T d g again fs)
    (Slice.prob (w.part a u x) / Slice.prob (w.event a u) =
      ∏ j, mass (x j) / norm ((w.build a u).excluded j)) ∧
    (∀ U ∈ w.part a u x, w.Complete base U d z n out choose ∧
      (∀ f ∈ fs, f.Stable T U base) ∧
      w.transcript base U (out:=out) again fs = w.transcript base T (out:=out) again fs) := by
  intro p h a u
  let s := w.history base T d g again fs
  obtain ⟨pr,main⟩ := w.driver_law base T d g s (fallback T base) hx
  refine ⟨pr,?_⟩
  intro U hu
  rw [part,Finset.mem_filter] at hu
  have stable := (w.replay_all T base p h s fs rfl hx (U:=U) hu.2).1
  have pass := w.interleave base T d p h s (fallback T base) hx (U:=U) hu.2
    (fun _ => State.initial) (fun k => (w.projected base T d g k).symm) g.run
  refine ⟨⟨pass,g.select⟩,stable,?_⟩
  unfold transcript
  apply congrArg (List.append _)
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  exact List.map_congr_left fun f hf => (stable f hf).1

#print axioms history_law
end
end Uniform2754.Menu.Transport.QueueSite.Layout

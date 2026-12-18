import Uniform2754TransportQueueSiteBaseSetup
import Uniform2754TransportRebaseRun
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

theorem summary_eq :
    w.summary b T d g again fs = w.filled b T (w.menus b T d g)
      (w.transcript b T (out:=out) again fs) :=
  w.runSetup_eq b T _ _ (w.history b T d g again fs)

omit [Fintype K] in
theorem rebase_menus :
    w.menus c (changeBase b c T) d (w.rebase_complete b c T d g) = w.menus b T d g :=
  funext (w.rebase_components b c T d g)

theorem rebase_summary :
    w.summary c (changeBase b c T) d (w.rebase_complete b c T d g) again fs =
      reset c (w.summary b T d g again fs) := by
  rw [summary_eq,summary_eq,w.rebase_menus b c T d g,w.rebase_transcript b c T out,
    w.rebase_filled]

def historyPart (g : w.Complete b T d z n out choose) (again : List K) (fs : List (Visit w))
    (x : K × Coord → Label) :=
  w.part (w.menus b T d g) (w.summary b T d g again fs) x

def historyEvent (g : w.Complete b T d z n out choose) (again : List K) (fs : List (Visit w)) :=
  w.event (w.menus b T d g) (w.summary b T d g again fs)

theorem rebase_historyPart (x : K × Coord → Label) :
    w.historyPart c (changeBase b c T) d (w.rebase_complete b c T d g) again fs x =
      (w.historyPart b T d g again fs x).map (changeBase b c).toEmbedding := by
  unfold historyPart
  rw [w.rebase_summary b c T d g,w.rebase_menus b c T d g]
  exact reset_part b c w _ _ (fun _ => rfl) x

theorem rebase_historyEvent :
    w.historyEvent c (changeBase b c T) d (w.rebase_complete b c T d g) again fs =
      (w.historyEvent b T d g again fs).map (changeBase b c).toEmbedding := by
  unfold historyEvent
  rw [w.rebase_summary b c T d g,w.rebase_menus b c T d g]
  exact reset_event b c w _ _ (fun _ => rfl)

theorem rebase_historyMass (x : K × Coord → Label) :
    let gc := w.rebase_complete b c T d g
    Slice.prob (w.historyPart c (changeBase b c T) d gc again fs x) =
      Slice.prob (w.historyPart b T d g again fs x) ∧
    Slice.prob (w.historyEvent c (changeBase b c T) d gc again fs) =
      Slice.prob (w.historyEvent b T d g again fs) := by
  dsimp only
  rw [w.rebase_historyPart b c T d g,w.rebase_historyEvent b c T d g]
  simp only [Slice.prob,Finset.card_map,and_self]

#print axioms rebase_historyEvent
#print axioms rebase_historyMass
end
end Uniform2754.Menu.Transport.QueueSite.Layout

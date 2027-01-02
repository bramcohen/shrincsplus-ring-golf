import Uniform2754TransportQueueSiteBaseFailed
import Uniform2754TransportRebaseRun
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
section
variable {K : Type} (w : Layout K) (b c : Base) (T : Table)
  (a : K → Accepted) (reads : Tape)

/-- In the canonical tape setup the input pairs, failed operands, and ordinary
answers are all derived, leaving only the accepted menus and the reads. -/
def blank : Setup K Tape where
  base _ := b
  fallback := fallback T b
  fixed _ := (0,0)
  ctrl := playback
  start := reads
  fuel := reads.length
  accept _ := True

def filled :=
  w.recorded a (blank (K:=K) b T reads) T

theorem rebase_blank :
    blank (K:=K) c (changeBase b c T) reads = reset c (blank (K:=K) b T reads) := by
  unfold blank reset
  rw [rebase_fallback]

theorem rebase_recorded {S : Type} (u : Setup K S) (ub : ∀ x, u.base x = b) :
    w.recorded a (reset c u) (changeBase b c T) = reset c (w.recorded a u T) := by
  have e : w.answer a (reset c u) (changeBase b c T) = w.answer a u T :=
    funext fun r => reset_reduced b c w a u ub (original (w.build a u)) T r
  unfold recorded
  rw [e]
  rfl

theorem rebase_filled :
    w.filled c (changeBase b c T) a reads = reset c (w.filled b T a reads) := by
  unfold filled
  rw [rebase_blank]
  exact w.rebase_recorded b c T a _ (fun _ => rfl)

variable [Fintype K] (p : K → Policy) (h : w.Won T b p)
  (s : Schedule w (w.winners T b p h))
theorem runSetup_eq :
    w.runSetup T b p h s = w.filled b T (accepted (w.winners T b p h)) s.reads := by
  rfl

#print axioms rebase_filled
#print axioms runSetup_eq
end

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

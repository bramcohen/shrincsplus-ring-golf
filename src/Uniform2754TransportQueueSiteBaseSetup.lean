import Uniform2754TransportQueueSiteBaseFailed
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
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
end Uniform2754.Menu.Transport.QueueSite.Layout

import Uniform2754TransportQueueSiteBase
import Uniform2754TransportRebase
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

variable (b c : Base) (T : Table)

theorem rebase_fallback :
    fallback (changeBase b c T) c = fallback T b := by
  have eq : operands (changeBase b c T) c = operands T b := by
    funext r i
    cases r <;> simp only [operands,rebase_q,rebase_h]
  unfold fallback
  rw [eq]

theorem rebase_input (r : Read Half) :
    Inputs.key (changeBase b c T) c r = switch b c (Inputs.key T b r) := by
  change physical c (fallback (changeBase b c T) c) r = switch b c (physical b (fallback T b) r)
  rw [rebase_fallback,physical_switch b c]

theorem rebase_public (r : Read Half) :
    publicValue r (label (changeBase b c T (Inputs.key (changeBase b c T) c r))) =
    publicValue r (label (T (Inputs.key T b r))) := by
  rw [rebase_input]
  exact congrArg (fun k => publicValue r (label (T k))) (twice b c _)

variable (j : Location)
theorem rebase_offers (s : State) :
    offers (changeBase b c T) c j s = offers T b j s := by
  unfold offers
  exact List.map_congr_left fun p _ => everywhere.rebase_delivered b c T j p

theorem rebase_attempt (r : Rule) :
    attempt (changeBase b c T) c j r = attempt T b j r := by
  have e : r.stop (changeBase b c T) c j = r.stop T b j :=
    funext fun s => congrArg (r.halt s) (rebase_offers b c T j s)
  simp only [attempt,rebase_chains,e]

theorem rebase_outcome (r : Rule) :
    outcome (changeBase b c T) c j r = outcome T b j r :=
  congrArg Attempt.final (rebase_attempt b c T j r)

variable {K : Type} (w : Layout K)

theorem rebase_visit (f : Visit w) :
    f.prefixReads (changeBase b c T) c = f.prefixReads T b := by
  simp only [Visit.prefixReads,Visit.full,rebase_outcome]

theorem rebase_stopped (f : Visit w) :
    f.stopped (changeBase b c T) c = f.stopped T b := by
  simp only [Visit.stopped,Visit.full,rebase_outcome,rebase_attempt]

theorem rebase_failed (fs : List (Visit w)) :
    w.failed (changeBase b c T) c fs = w.failed T b fs := by
  simp only [failed,rebase_stopped]

theorem rebase_transcript {A : Type} (out : Cursor K A) (again : List K) (fs : List (Visit w)) :
    w.transcript c (changeBase b c T) (out:=out) again fs =
      w.transcript b T (out:=out) again fs := by
  simp only [transcript,rebase_visit]

#print axioms rebase_public
#print axioms rebase_transcript
end
end Uniform2754.Menu.Transport.QueueSite.Layout

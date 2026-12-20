import Uniform2754HighSourceOrderedEventOrdGuardRedirect
import Uniform2754HighSourceOrderedEventOrdGuardParent

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
open _root_.Short2755.Primary.RootGame.Alias29 (step)
variable (k : Fin 3) (x z : Ticket)

theorem kept_log {t : ℕ} (ht : 44 ≤ t) :
    logEvent k x (fun _ => True) (kept k x z) t := by
  refine ⟨fun _ _ => trivial,?_⟩
  intro w hw y hy
  have hp := log_prefix k x _ w hy ht
  exact ⟨trivial,fun i hi => (hp.2.1 i hi).trans (hw.2.1 i hi),
    fun i hi => (hp.2.2 i hi).trans (hw.2.2 i hi)⟩

theorem kept_parent {t : ℕ} (ht : 44 ≤ t) (hu : t < 46) :
    probability (fun y => kept k x z y ∧ otherParent k x t y) ≤
      probability (kept k x z) * (2/2048) :=
  parent_cost k x _ hu
    ((log_exposed k x (fun _ => True) z (fun _ _ _ => Iff.rfl) (by decide : 44 ≤ 46)).later ht)
    (kept_log k x z ht)

theorem turn_parent (u v : Bool) :
    probability (fun y => kept k x z y ∧
      (Event.terminal k y).mid ≠ step (Event.terminal k x).x u ∧
      Pair (Event.terminal k y).mid (step (step (Event.terminal k x).x u) v)) ≤
      probability (kept k x z) * (2/2048) := by
  obtain ⟨w,hw,h1,h2⟩ := redirect x u v
  have ha := kept_parent k w z (by decide : 44 ≤ 45) (by decide)
  rw [redirect_log k x z hw] at ha
  apply le_of_eq_of_le _ ha
  apply prob_congr
  intro y
  have he : (Event.path k w).site 45 = step (Event.terminal k x).x u := by
    rw [(Event.path k w).follows 44,low_site k hw (by decide : 44 ≤ 44)]
    exact congrArg _ h1
  have hf : (Event.path k w).site 46 = step (step (Event.terminal k x).x u) v := by
    rw [(Event.path k w).follows 45,he]
    exact congrArg _ h2
  unfold otherParent onS
  rw [hf,he]
  rfl

#print axioms turn_parent
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

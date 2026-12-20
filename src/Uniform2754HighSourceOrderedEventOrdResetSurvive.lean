import Uniform2754HighSourceOrderedEventOrdResetLoss
import Uniform2754HighSourceOrderedEventOrdResetHazard

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

def survive (a n : ℕ) (s : Ticket) := H s ∧ quiet k x a (a+n) s

theorem survive_step {a n : ℕ} (hr : Exposed k a H)
    (hn : 3 ≤ n) (ht : a+n < 46) :
    probability (survive k x H a n) ≤ probability (survive k x H a (n+1)) +
      probability H * (rateAfter n + rateAfter n * (1/2)) := by
  let K := survive k x H a n
  let N := survive k x H a (n+1)
  let R := fun y => K y ∧ resolves k x y (a+n)
  let A := fun y => K y ∧ onS k x y (a+n+1)
  have ho : ∀ s, K s → ¬onS k x s (a+n) := by
    intro s hs
    have h := (hs.2 (a+n-1) (by omega) (by omega)).2
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ a+n)] at h
  have hh := hazard k x H hr (Nat.le_add_right a n) ht K (fun _ h => h.1) ho
  rw [Nat.add_sub_cancel_left] at hh
  have hp : probability (fun s => K s ∧ ¬N s) ≤ probability R + probability A := by
    let B := fun s => K s ∧ ¬N s
    have h₁ : probability B ≤ probability R + probability (fun s => B s ∧ ¬R s) :=
      lost_mass B R
    refine h₁.trans (add_le_add le_rfl (probMono ?_))
    intro s hs
    have h := hs.1.1
    refine ⟨h,?_⟩
    by_contra ha
    apply hs.1.2
    refine ⟨h.1,?_⟩
    intro d hl hd
    by_cases e : d = a+n
    · subst d
      exact ⟨fun hp => hs.2 ⟨h,hp⟩,ha⟩
    exact h.2 d hl (by omega)
  apply (lost_mass K N).trans
  refine add_le_add le_rfl (hp.trans ?_)
  rw [mul_add,←mul_assoc (probability H) (rateAfter n)]
  exact add_le_add hh.1 hh.2

#print axioms survive_step
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

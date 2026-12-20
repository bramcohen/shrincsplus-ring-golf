import Uniform2754HighSourceOrderedEventPattern
import Uniform2754HighSourceCensusRate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (H : Ticket → Prop)

def SiteLaw (t : ℕ) (f : ℚ) : Prop :=
  ∀ S : Finset Site, probability (fun y => H y ∧ (Event.path k y).site t ∈ S) ≤
    probability H * (S.card * f)

theorem released_law {s t : ℕ} (hx : Exposed k s H) (hu : s+11 ≤ t) (ht : t ≤ 46) :
    SiteLaw k H t (1/2048) := by
  intro S
  apply (aliasAfter hx (by omega : s ≤ t) ht S).trans
  apply mul_le_mul_of_nonneg_left _ (probNN _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact rateAfter_floor (by omega)

def ranksOnly := ∀ y z : Ticket, y.2 = z.2 → (H y ↔ H z)

theorem fresh_law (hr : ranksOnly H) {t : ℕ} (ht : t ≤ 46) :
    SiteLaw k H t (rateWide k t) := by
  intro S
  let P := fun y : Ticket => (Event.path k y).site t ∈ S
  have hP : ∀ y z : Ticket, y.1 = z.1 → (P y ↔ P z) := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ e
    change a = a' at e
    subst a'
    rfl
  have he := prob_coords (default : Ticket) P H hP hr
  have eq : (fun y => H y ∧ (Event.path k y).site t ∈ S) = (fun y => P y ∧ H y) :=
    funext fun _ => propext and_comm
  rw [eq,he,mul_comm]
  exact mul_le_mul_of_nonneg_left (aliasWide k ht S) (probNN H)

#print axioms fresh_law
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

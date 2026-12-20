import Uniform2754HighSourceOrderedEventOrdSortBound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (b : Fin 11)

def targetKey (u : WordIndex b) : Days → ℚ :=
  frequency (wordDigits b u) (wordDigits b)

/-- Integrate a fixed bound over a target event stable under exchange
of the current word. The weight of the event may be zero. -/
theorem target_le (K : Ticket → Prop) (hK : freeWord b K) (V : Ticket → ℚ)
    (s : ℚ) (F : (Days → ℚ) → ℚ)
    (h : ∀ x, K x → V x ≤ s * F (targetKey b (readWord b x))) :
    weight K V ≤ probability K * (s * targetMix (targetKey b) F) := by
  have he : weight K (fun x => s * F (targetKey b (readWord b x))) =
      probability K * (s * targetMix (targetKey b) F) := by
    rw [weight_mul,weight_word b K hK (fun u => F (targetKey b u)),avg_targets,mul_left_comm]
  rw [←he]
  unfold weight
  apply avgMono
  intro x
  by_cases hx : K x
  · simp only [hx,ite_true]
    exact h x hx
  simp [hx]

#print axioms target_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

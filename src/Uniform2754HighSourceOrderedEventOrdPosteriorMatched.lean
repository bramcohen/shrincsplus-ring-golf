import Uniform2754HighSourceOrderedEventOrdPosteriorCount

/-! An actual history matching the product event gives equality for every continuation, including empty histories. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} {X : Type} [Fintype X]
    (k : Fin 3) (x : Ticket) (D : BlockData q X)

omit [Fintype X] in
theorem matched_mass (i : ℕ) (z w : X) (E : Bucket q → Prop)
    (h : ∀ v, E v ↔ history (D.hist i z) v) :
    probability (advance k x D i z E w) = probability E * kernelT k x D i z w := by
  have he : E = history (D.hist i z) := funext fun v => propext (h v)
  subst E
  let H := history (D.hist i z)
  let A := advance k x D i z H w
  have hk : kernelT k x D i z w = probability A / probability H := by
    unfold kernelT transition A advance H passes
    simp only [and_assoc]
  rw [hk]
  by_cases hp : probability H = 0
  · have hz : probability A = 0 :=
      le_antisymm ((probMono (P := A) (Q := H) fun v hv => hv.1).trans hp.le) (probNN _)
    change probability A = probability H * _
    rw [hp,hz,zero_mul]
  · exact (mul_div_cancel₀ _ hp).symm

theorem matched_continuation (n : ℕ) (start : X) (g : X → ℚ)
    (h : ∀ i z E, Reach k x D n start (i+1) z E → ∀ v, E v ↔ history (D.hist i z) v) :
    ConditionalContinuation k x D n start g := by
  intro i z E hr
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro w _
  rw [matched_mass k x D i z w E (h i z E hr),mul_assoc]

#print axioms matched_continuation
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

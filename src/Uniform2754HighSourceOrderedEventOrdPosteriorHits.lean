import Uniform2754HighSourceOrderedEventOrdPosteriorCount

/-! The terminal event uses the full Guard, including both GuardX alternatives. The screen can retain marker and window restrictions. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} (k : Fin 3) (x : Ticket) (screen E : Bucket q → Prop)

def guardHits (v : Bucket q) : Prop :=
  E v ∧ screen v ∧ Guard (Event.terminal k ∘ v) (Event.terminal k x)

def guardRate : ℚ := (bucketCount (guardHits k x screen E) : ℚ) / bucketCount E

theorem guardRate_mass :
    probability (guardHits k x screen E) = probability E * guardRate k x screen E := by
  have hr : guardRate k x screen E = probability (guardHits k x screen E) / probability E := by
    rw [bucket_mass,bucket_mass,div_div_div_cancel_right₀ (bucket_total_pos q).ne']
    rfl
  rw [hr]
  by_cases hp : probability E = 0
  · have hz : probability (guardHits k x screen E) = 0 :=
      le_antisymm ((probMono (P := guardHits k x screen E) (Q := E)
        fun v hv => hv.1).trans hp.le) (probNN _)
    rw [hp,hz,zero_mul]
  · exact (mul_div_cancel₀ _ hp).symm

theorem guarded_physical (j : ℕ) (m : Fin 9)
    (hs : ∀ v, physicalEvent k q j m x v → screen v) :
    probability (fun v => E v ∧ physicalEvent k q j m x v) ≤
      probability E * guardRate k x screen E := by
  rw [← guardRate_mass]
  exact probMono fun v hv => ⟨hv.1,hs v hv.2,hv.2.1.1.1.2⟩

#print axioms guarded_physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

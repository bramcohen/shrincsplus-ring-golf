import Uniform2754HighSourceOrderedEventOrdNegativeRates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (A B C : Ticket → Prop)

theorem prob_parts (he : ∀ y, A y ↔ B y ∨ C y)
    (hd : ∀ y, B y → ¬C y) :
    probability A = probability B + probability C := by
  unfold probability
  rw [← avgPlus]
  congr 1
  funext y
  by_cases h : B y
  · simp [Contacts.Masks.ind,he y,h,hd y h]
  simp [Contacts.Masks.ind,he y,h]

theorem charge_parts (he : ∀ y, A y ↔ B y ∨ C y)
    (hd : ∀ y, B y → ¬C y) {t : ℕ} {f : ℚ} (hb : Charges k x B t f)
    (hc : Charges k x C t f) : Charges k x A t f := by
  have hv : ∀ P : Ticket → Prop, probability (fun y => A y ∧ P y) =
      probability (fun y => B y ∧ P y) + probability (fun y => C y ∧ P y) := by
    intro P
    apply prob_parts
    · exact fun y => by rw [he y,or_and_right]
    exact fun y h h' => hd y h.1 h'.1
  unfold Charges
  rw [hv,hv,prob_parts A B C he hd,add_mul,add_mul]
  exact ⟨add_le_add hb.1 hc.1,add_le_add hb.2 hc.2⟩

#print axioms charge_parts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

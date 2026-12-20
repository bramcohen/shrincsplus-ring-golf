import Uniform2754HighSourceOrderedEventOrdLinkClass
import Uniform2754HighSourceOrderedEventOrdLinkVector
import Uniform2754HighSourceOrderedEventOrdSliceIntegrate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

abbrev Population (n : ℕ) := Ticket × Helpers n

variable (k : Fin 3) (b : Fin 11) {n : ℕ} (z : Population n)

def helperCell (y : Helpers n) :=
  ∀ i, sameLog k z.1 (fun _ => True) (z.2 i) (4*b.val) (y i)

def jointCell (w : Population n) := targetPast k b z.1 w.1 ∧ helperCell k b z w.2

def jointKey :=
  (pastKey k b z.1,fun i => logKey k z.1 (4*b.val) (z.2 i))

theorem jointKey_eq (w : Population n) :
    jointKey k b w = jointKey k b z ↔ jointCell k b z w := by
  unfold jointKey jointCell helperCell
  rw [Prod.mk.injEq,pastKey_eq]
  apply and_congr_right
  intro h
  rw [funext_iff]
  apply forall_congr'
  intro i
  have he : logKey k w.1 (4*b.val) (z.2 i) = logKey k z.1 (4*b.val) (z.2 i) := by
    unfold logKey
    apply Prod.ext
    · funext d
      have e : resolves k w.1 (z.2 i) (↑d) ↔ resolves k z.1 (z.2 i) (↑d) := by
        simp only [resolves,h.1,h.2 _ d.isLt]
      simp only [e]
    funext d
    have e : onS k w.1 (z.2 i) (↑d) ↔ onS k z.1 (z.2 i) (↑d) := by
      simp only [onS,h.1]
    simp only [e]
  rw [←he,←past_log k b h (fun _ => True)]
  simpa only [true_and] using key_iff k w.1 (fun _ => True) (4*b.val) (w.2 i) (z.2 i)

#print axioms jointKey_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

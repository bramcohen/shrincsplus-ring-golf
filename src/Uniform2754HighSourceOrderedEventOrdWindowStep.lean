import Uniform2754HighSourceOrderedEventOrdWindowSlots

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace WindowRow
variable (B : WindowRow) (k : Fin 3) (b : Fin 11) (q m : ℕ)

/-- Physical input for the marker part of a block. The cell on the right
is a free-helper history, with the same entry column. No numerical
codebook prices appear in this input. -/
def MarkerStep (v : ℕ → ℚ) (c : ℕ) (value : ℚ) : Prop :=
  ∃ pay : Mark → ℚ, value ≤ ∑ a, B.mass a * pay a ∧
    ∀ a, 0 < B.mass a → ∃ s : B.Slots k b q m c,
      probability (jointCell k b s.z) * pay a ≤
        weight (jointCell k b s.z) (evaluate k b (B.plan q v a))

theorem checked_marker {u v : ℕ → ℚ} (h : B.Checked k b q m u v)
    (hp : B.Padding k b q m v) {c : ℕ} (hc : c ≤ 16)
    {value : ℚ} (he : B.MarkerStep k b q m v c value) : value ≤ u c := by
  obtain ⟨pay,hl,he⟩ := he
  apply hl.trans
  apply le_trans _ (h.rows c hc)
  apply sum_le_sum
  intro a _
  rcases (h.nonneg a).eq_or_lt with ha | ha
  · simp [←ha]
  obtain ⟨s,hs⟩ := he a ha
  exact mul_le_mul_of_nonneg_left (slot_bound h hp a s hs) ha.le

#print axioms checked_marker
end WindowRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

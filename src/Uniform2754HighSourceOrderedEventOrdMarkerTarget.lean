import Uniform2754HighSourceOrderedEventOrdMarkerBook

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker
variable (k : Fin 3) (b : Fin 11) (p : Phase) (c t : ℕ) (fee : Fin 4 → ℚ)

theorem target_good (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1)
    {v : ℕ → ℚ} (hn : ∀ i ≤ 16, 0 ≤ v i) :
    Good (targetValue k b p c t fee v) := by
  constructor
  · intro x n
    have he : targetValue k b p c t fee (fun _ => 0) x n = 0 := by
      simp [targetValue,targetMix,bookPay,winPay]
    rw [←he]
    exact target_upper k b p c t fee hf le_rfl (fun _ _ => le_rfl) hn n
  intro x y h n
  exact target_upper k b p c t fee hf h hn (fun _ _ => le_rfl) n

theorem Good.scale {v : Value} (h : Good v) {a : ℚ} (ha : 0 ≤ a) :
    Good (fun x n => a * v x n) :=
  ⟨fun x n => mul_nonneg ha (h.nn x n),
    fun hxy n => mul_le_mul_of_nonneg_left (h.mono hxy n) ha⟩

#print axioms target_good
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

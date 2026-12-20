import Uniform2754HighSourceOrderedEventOrdMarkerGroup

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker

structure Fees where
  miss : Fin 4 → ℚ
  nn : ∀ d, 0 ≤ miss d
  le : ∀ d, miss d ≤ 1

namespace Fees
variable (a : Fees) {f g : Value}

def day (d : Fin 4) (v : Value) : Value :=
  fun x n => a.miss d * v x n + (1-a.miss d) * v (paid d x) n

def applyDays (v : Value) (ds : List (Fin 4)) : Value := ds.foldr a.day v

theorem good (d : Fin 4) (h : Good f) : Good (a.day d f) := by
  have he := sub_nonneg.mpr (a.le d)
  exact ⟨fun _ _ => add_nonneg (mul_nonneg (a.nn d) (h.nn _ _)) (mul_nonneg he (h.nn _ _)),
    fun hxy n => add_le_add (mul_le_mul_of_nonneg_left (h.mono hxy n) (a.nn d))
      (mul_le_mul_of_nonneg_left (h.mono (pay_mono d hxy) n) he)⟩

theorem apply_good (ds : List (Fin 4)) (h : Good f) : Good (a.applyDays f ds) := by
  induction ds with
  | nil => exact h
  | cons d ds ih => exact a.good d ih

theorem upper (b : Fees) (d : Fin 4) (h : b.miss d ≤ a.miss d)
    (hg : Good g) (he : f ≤ g) : a.day d f ≤ b.day d g := by
  intro x n
  apply (add_le_add (mul_le_mul_of_nonneg_left (he x n) (a.nn d))
    (mul_le_mul_of_nonneg_left (he (paid d x) n) (sub_nonneg.mpr (a.le d)))).trans
  unfold day
  linarith only [mul_nonneg (sub_nonneg.mpr h)
    (sub_nonneg.mpr (hg.mono (pay_le d x) n))]

#print axioms upper
end Fees
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

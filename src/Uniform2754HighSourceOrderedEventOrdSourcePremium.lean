import Uniform2754HighSourceOrderedEventOrdMarkerGood

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

/-- Increasing differences between payments on distinct days. -/
def Complementary (f : Value) :=
  ∀ d e : Fin 4, d ≠ e → ∀ x n, f (paid d x) n - f x n ≤
    f (paid d (paid e x)) n - f (paid e x) n

def premium (R : Schedule) (f : Value) (x : Res) (n : ℕ) : List (Fin 4) → ℚ
  | [] => 0
  | d :: ds => (R d).resolve * (f (paid d x) n - f x n) +
      (R d).arrive * roll R f ds .companion x n + premium R f x n ds

theorem premium_mono (R : Schedule) {f : Value} (hf : Marker.Good f) (hc : Complementary f)
    (x : Res) (n : ℕ) (e : Fin 4) (ds : List (Fin 4)) (he : e ∉ ds) :
    premium R f x n ds ≤ premium R f (paid e x) n ds := by
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih =>
    rw [List.mem_cons,not_or] at he
    rw [premium,premium]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (hc d e (Ne.symm he.1) x n) (R d).resolve_nn)
      (mul_le_mul_of_nonneg_left ((roll_good R hf ds .companion).mono (pay_le e x) n)
        (R d).arrive_nn)) (ih he.2)

#print axioms premium_mono
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

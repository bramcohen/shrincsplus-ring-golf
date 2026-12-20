import Uniform2754HighSourceOrderedEventOrdWindowData

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def charge (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => x + charge x n ^ 2

theorem charge_nn {x : ℚ} (h : 0 ≤ x) (n : ℕ) : 0 ≤ charge x n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact add_nonneg h (sq_nonneg _)

theorem charge_bound {x c : ℚ} (hx : 0 ≤ x) (h : x + c^2 ≤ c) (n : ℕ) :
    charge x n ≤ c := by
  induction n with
  | zero => exact (add_nonneg hx (sq_nonneg c)).trans h
  | succ n ih =>
    rw [charge]
    exact (add_le_add_right (pow_le_pow_left₀ (charge_nn hx n) ih 2) x).trans h

theorem charge_units (a c F : ℕ) (hf : 0 < F) (h : a*F+c^2 ≤ c*F) (n : ℕ) :
    charge ((a:ℚ)/F) n ≤ (c:ℚ)/F := by
  apply charge_bound (by positivity)
  have hq : (a:ℚ)*F+c^2 ≤ c*(F:ℚ) := by exact_mod_cast h
  field_simp
  nlinarith

#print axioms charge_units
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

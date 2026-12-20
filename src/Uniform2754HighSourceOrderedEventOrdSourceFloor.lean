import Uniform2754HighSourceOrderedEventOrdSourceClosure
import Uniform2754HighSourceOrderedEventOrdSourceUnpaid

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem miss_step {D x y : ℕ} (hd : 0 < D) {b v : ℚ}
    (hv : (x:ℚ)/D ≤ v) (hb : b ≤ 1) (hy : b ≤ (y:ℚ)/D) :
    ((x*(D-y)/D : ℕ) : ℚ)/D ≤ v*(1-b) := by
  have hu : (0:ℚ) < D := by positivity
  have hm : ((D-y : ℕ) : ℚ)/D ≤ 1-b := by
    rcases le_total y D with h|h
    · rw [Nat.cast_sub h,sub_div,div_self hu.ne']
      exact sub_le_sub_left hy _
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div]
    exact sub_nonneg.mpr hb
  apply le_trans _ (mul_le_mul hv hm (by positivity) ((by positivity : (0:ℚ) ≤ x/D).trans hv))
  rw [div_mul_div_comm,div_le_div_iff₀ hu (by positivity)]
  have hh : ((x*(D-y)/D : ℕ) : ℚ)*D ≤ (x:ℚ)*((D-y : ℕ):ℚ) := by
    exact_mod_cast Nat.div_mul_le_self (x*(D-y)) D
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hh hu.le

#print axioms miss_step
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

import Uniform2754HighSourceOrderedEventOrdBillCode
import Uniform2754HighSourceOrderedEventOrdPackCensus

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill.Page

variable (A : Page)

theorem row_ok (T : ℕ) (limit size : ℕ → ℕ)
    (h : A.rejected T limit size = 0) {c : ℕ} (hc : c ≤ 16) :
    A.defects c = 0 ∧ A.total c true * T ≤ limit c * size c + A.total c false * T := by
  rw [rejected,Raw.acc_sum,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
  have he := h c (mem_range.mpr (show c < 17 by omega))
  have hp : A.passes c T (limit c) (size c) = true := by
    by_contra hn
    simp [hn] at he
  simpa only [passes,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using hp

theorem fits_at {c : ℕ} (h : A.defects c = 0) {i : ℕ} (hi : i < 16) (b : Bool) :
    A.left 1 i * A.right b 1 c i < A.radix := by
  rw [defects,Raw.acc_sum,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
  have he := h i (mem_range.mpr hi)
  have hp : A.fits c i = true := by
    by_contra hn
    simp [hn] at he
  rw [fits,decide_eq_true_eq,mul_add] at hp
  cases b <;> omega

#print axioms fits_at
#print axioms row_ok
end Packed.Markers.Bill.Page
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

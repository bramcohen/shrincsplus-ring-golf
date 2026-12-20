import Uniform2754HighSourceOrderedEventOrdBillValid
import Uniform2754HighSourceOrderedEventOrdBillWindow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill.Fields

theorem group {n : ℕ} (a : ℕ → Fields) (t : ℕ) (limit : ℕ → ℕ → ℕ)
    (he : _root_.Alias29.FastRows.acc (fun i => (a i).defects t (limit i)) n = 0)
    {i : ℕ} (hi : i < n) :
    (a i).Valid ∧ (∀ c < 16, limit i c ≤ limit i (c+1)) ∧
      (a i).page.rejected 1 (limit i) ((a i).denom t) = 0 := by
  rw [Raw.acc_sum,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at he
  have h := he i (mem_range.mpr hi)
  rw [defects,Nat.add_eq_zero_iff,Nat.add_eq_zero_iff] at h
  exact ⟨(a i).valid h.1.1,monotone_ok h.1.2,h.2⟩

#print axioms group
end Packed.Markers.Bill.Fields
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

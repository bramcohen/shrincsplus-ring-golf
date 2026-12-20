import Uniform2754HighSourceOrderedEventOrdBillChecked

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill

theorem accepted {n : ℕ} (A : ℕ → Page) (limit : ℕ → ℕ → ℕ) (size : ℕ → ℕ)
    (he : _root_.Alias29.FastRows.acc (fun i => (A i).rejected 1 (limit i) size) n = 0)
    {i : ℕ} (hi : i < n) :
    (A i).rejected 1 (limit i) size = 0 := by
  rw [Raw.acc_sum,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at he
  exact he i (mem_range.mpr hi)

theorem cancel {D : ℕ} (A : Page) (I : Invoice D) (p : Phase) (q m : ℕ)
    (h : Match A I p q m) (size : ℕ → ℕ)
    (hs : ∀ c ≤ 16, I.size p q m c = size c * I.T)
    (he : A.rejected 1 I.ceiling size = 0) (c : ℕ) (hc : c ≤ 16) :
    I.Check p q m c := by
  obtain ⟨hf,hu⟩ := A.row_ok _ _ _ he hc
  rw [charge_eq A I p q m h hc true,charge_eq A I p q m h hc false,mul_one,mul_one] at hu
  refine ⟨cap A I p q m h hc hf true,cap A I p q m h hc hf false,?_⟩
  rw [hs c hc,←mul_assoc,←add_mul]
  exact Nat.mul_le_mul_right _ hu

#print axioms cancel
end Packed.Markers.Bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

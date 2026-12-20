import Uniform2754HighSourceOrderedEventOrdBillBounds
import Uniform2754HighSourceOrderedEventOrdBillFrame
import Uniform2754HighSourceOrderedEventOrdPackCensus

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill

theorem count_ok {n : ℕ} {f : ℕ → Bool} (h : countBad n f = 0)
    {i : ℕ} (hi : i < n) : f i = true := by
  rw [countBad,Raw.acc_sum,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
  have he := h i (mem_range.mpr hi)
  by_contra hn
  simp [hn] at he

theorem monotone_ok {v : ℕ → ℕ} (h : monotone v = 0) (i : ℕ) (hi : i < 16) :
    v i ≤ v (i+1) := by
  unfold monotone at h
  exact of_decide_eq_true (count_ok h hi)

namespace Fields
variable (a : Fields)

theorem valid (h : a.bad = 0) : a.Valid := by
  rw [bad,Nat.add_eq_zero_iff] at h
  have hd (d : ℕ) (hd : d < 4) : a.miss d ≤ a.D ∧ a.fees d ≤ a.F := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using count_ok h.1 hd
  refine ⟨?_,fun d hs => (hd d hs).1,fun d hs => (hd d hs).2⟩
  intro i hi d hs
  have he := count_ok h.2 hi
  rw [beq_iff_eq] at he
  exact of_decide_eq_true (count_ok he hs)

#print axioms valid
end Fields
end Packed.Markers.Bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

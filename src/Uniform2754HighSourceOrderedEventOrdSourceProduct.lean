import Uniform2754HighSourceOrderedEventOrdSourceFloor

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
variable {charges : ℕ} (plans : Code.Plans charges) (sites : ℕ → Code.Site)

theorem unpaid_bound (g j m : ℕ) (b : ℕ → ℚ)
    (h : ∀ i < m, b i ≤ 1 ∧ b i ≤ (Code.Plans.rowPrice plans (sites i) g j : ℚ)/2^48) :
    (Code.Plans.unpaid plans sites g j m : ℚ)/2^48 ≤ ∏ i ∈ range m, (1-b i) := by
  induction m with
  | zero =>
    rw [Code.Plans.unpaid,range_zero,prod_empty,Nat.cast_pow,Nat.cast_ofNat]
    exact le_of_eq (div_self (by positivity))
  | succ m ih =>
    rw [Code.Plans.unpaid,prod_range_succ]
    have hh := h m (Nat.lt_succ_self _)
    have ht := ih (fun i hi => h i (by omega))
    have hu := miss_step (D := 2^48) (x := Code.Plans.unpaid plans sites g j m)
      (y := Code.Plans.rowPrice plans (sites m) g j) (by decide)
      (v := ∏ i ∈ range m, (1-b i)) (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ht)
      hh.1 (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh.2)
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hu

#print axioms unpaid_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

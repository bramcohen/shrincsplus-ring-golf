import Uniform2754IncompleteD1ByCount
import Uniform2754IncompleteD1BillPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

namespace Schedule
variable (s : Schedule) (book : hasPrices) (M : ℕ → ℚ≥0)
variable {q t m L c : ℕ} (hi : q ≤ 28)

theorem skipped (off : useForest s.forest q L ≠ true) :
    (s.bill book M q t m hi).piece M L c = 0 := by
  unfold Bill.piece Bill.priceAt
  split
  · split
    · rename_i h
      have e : s.explicit q m L = true := h.1
      simp only [explicit,Bool.or_eq_true,decide_eq_true_eq] at e
      exact (off (e.resolve_right (fun z => h.2.1 z.2))).elim
    · exact zero_mul _
  · rfl

theorem sixLengths (le : c ≤ q) :
    (s.bill book M q t m hi).byCount M c =
      ∑ x ∈ range (min (gapLimit q (t+11)) 6), (s.bill book M q t m hi).piece M (x+1) c := by
  unfold Bill.byCount
  symm
  apply sum_subset (range_mono (min_le_left _ _))
  intro x hx gone
  rw [mem_range] at hx gone
  by_cases few : c ≤ x+1
  · rw [Bill.piece,s.missing book hi M t m _ c (.inr (.inr (.inr few))),zero_mul,ite_self]
  apply s.skipped
  intro live
  simp only [useForest,Bool.and_eq_true,decide_eq_true_eq] at live
  omega

#print axioms sixLengths
end Schedule
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

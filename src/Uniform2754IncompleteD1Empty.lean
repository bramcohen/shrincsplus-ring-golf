import Uniform2754IncompleteD1EmptyCases
import Uniform2754IncompleteD1Invoice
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

theorem noTravel (book : hasPrices) (a : Schedule) (M : ℕ → ℚ≥0)
    (q t m L : ℕ) (hi : q ≤ 28) (len : L ≤ 8)
    (short : Layout.Backward.maxTravel m q L < 2048-L) :
    (a.bill book M q t m hi).atLength M L = 0 := by
  have e : (a.bill book M q t m hi).explicitForest L = true := by
    change a.explicit q m L = true
    simp [Schedule.explicit,len,short]
  rw [Bill.atLength,if_pos e]
  apply sum_eq_zero
  intro c _
  rw [Bill.priceAt,dif_neg (by intro h; exact h.2.1 short),zero_mul]

theorem emptyCovered (book : hasPrices) {i : Fin 28} {j : Fin 44} {k : Fin 3}
    (h : emptyRow i j k) : Covered book i j k := by
  let a : Schedule :=
    ⟨fun _ => false,fun _ _ _ => 0,fun _ => 0,fun _ => 1,fun _ => 1,fun _ _ => 1⟩
  refine ⟨a,?_⟩
  have zero : ∑ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
      (atCell book a i j k).atLength (moments j k i) (s+1) = 0 := by
    apply sum_eq_zero
    intro s hs
    have lt := mem_range.mp hs
    exact noTravel book a _ _ _ _ _ i.isLt (lt.trans_le h.1)
      (h.2 ⟨s,lt.trans_le h.1⟩ lt)
  rw [cellCost,zero,mul_zero,NNRat.cast_zero,mul_zero,mul_zero,zero_mul]
  positivity

theorem nine (book : hasPrices) : ∀ x ∈ emptyCases, Covered book x.1 x.2.1 x.2.2 :=
  fun x hx => emptyCovered book (casesChecked x hx)

#print axioms nine
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

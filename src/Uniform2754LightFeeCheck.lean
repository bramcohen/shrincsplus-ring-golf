import Uniform2754LightColdCheck
import Uniform2754LightTableFee

/-! UNTESTED. The stored table of the tariff from the packed cold check.  `dotsUpper_of_check` bounds the two cold
dots against the paired fee-table rows by one extracted field of the product of two stored words; here the paired
rows are the `tableJ` sums of a fee table, so every active row of `TableBound` is certified by one `coldCheck`, the
width identity and the per-cell comparisons.  Pure composition of `dotsUpper_of_check` and `tableBound_of_feeTable`.
No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

theorem tableBound_of_feeCheck (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (T : ℕ → ℕ)
    (hq : q ≤ 28) (F : FeeTable) (ok : FeeTableBound gridUnit q inc F)
    (rows : ∀ x < (q+1)^2, w.k+w.x+x%(q+1)+x/(q+1) ≤ q → digitArrival i q w x ≠ 0 →
      ∃ M b A C X Y : ℕ, coldCheck M b A C X Y = true ∧
        M = q-(WideFinal.advance w (x%(q+1)) (x/(q+1))).k-(WideFinal.advance w (x%(q+1)) (x/(q+1))).x ∧
        (∀ a < min 25 M+1, ∀ j < M-a+1,
          let u := pairOffset M a+j
          let v := pairOffset M a+(M-a+1+j)
          coldRows q 0 (WideFinal.advance w (x%(q+1)) (x/(q+1))) 0 0 a j ≤ coldField b X u ∧
          coldRows q 2 (WideFinal.advance w (x%(q+1)) (x/(q+1))) 0 0 a j ≤ coldField b X v ∧
          (tableJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 0 a j +
            tableJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 1 a j) ≤ coldPrice M b Y u ∧
          (tableJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 2 a j +
            tableJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 3 a j) ≤ coldPrice M b Y v) ∧
        coldField b (X*Y) (pairSize M-1) * (4096*23120)^(q-w.k-w.x-(x%(q+1)+x/(q+1))) ≤ T x) :
    TableBound i q inc fst w T := by
  refine tableBound_of_feeTable i q inc fst w T hq F ok ?_
  intro x hx act nz
  obtain ⟨M, b, A, C, X, Y, hc, hM, cells, hT⟩ := rows x hx act nz
  exact le_trans (dotsUpper_of_check q w (x%(q+1)) (x/(q+1)) _ _ M b A C X Y hc hM cells) hT

#print axioms tableBound_of_feeCheck
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

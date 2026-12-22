import Uniform2754LightFeeCheck
import Uniform2754LightFeeSources

/-! UNTESTED. The window check of the first source from stored row witnesses.

Layout of the stored data (one record per `(i, w, x)` of the domain, `x < (q+1)^2` with `w.k+w.x+x%(q+1)+x/(q+1) <= q`
and nonzero arrival), field order `M b A C X Y`: the six naturals of `coldCheck`, packed words `X` (cold rows) and `Y`
(paired price rows), `M` the cold triangle size, `b` the field width, `A`, `C` the carry room and the price cap.
The stored table is then `witnessTable`: one field of the product `X*Y` times the shared scale, so the Boolean window
check `2^144 * tableLoop <= L * vDen` costs one big multiplication and a shift per row.  The per-row side conditions
(`coldCheck`, the size identity, and the cell comparisons `RowCells` against the cold rows and the paired fee rows) are
the hypothesis `good`; `RowCells` is what the computable Cold/Hot/Fee mirrors discharge.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

structure RowWitness where
  M : ℕ
  b : ℕ
  A : ℕ
  C : ℕ
  X : ℕ
  Y : ℕ

def witnessTable (q : ℕ) (w : Window) (wit : ℕ → RowWitness) (x : ℕ) : ℕ :=
  coldField (wit x).b ((wit x).X * (wit x).Y) (pairSize (wit x).M - 1) *
    (4096*23120)^(q-w.k-w.x-(x%(q+1)+x/(q+1)))

def RowCells (F : FeeTable) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (x : ℕ)
    (r : RowWitness) : Prop :=
  ∀ a < min 25 r.M+1, ∀ j < r.M-a+1,
    let u := pairOffset r.M a+j
    let v := pairOffset r.M a+(r.M-a+1+j)
    coldRows q 0 (WideFinal.advance w (x%(q+1)) (x/(q+1))) 0 0 a j ≤ coldField r.b r.X u ∧
    coldRows q 2 (WideFinal.advance w (x%(q+1)) (x/(q+1))) 0 0 a j ≤ coldField r.b r.X v ∧
    (tableJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 0 a j +
      tableJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 1 a j) ≤ coldPrice r.M r.b r.Y u ∧
    (tableJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 2 a j +
      tableJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 3 a j) ≤ coldPrice r.M r.b r.Y v

theorem tableBound_of_witnesses (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (hq : q ≤ 28)
    (F : FeeTable) (ok : FeeTableBound gridUnit q inc F) (wit : ℕ → RowWitness)
    (good : ∀ x < (q+1)^2, w.k+w.x+x%(q+1)+x/(q+1) ≤ q → digitArrival i q w x ≠ 0 →
      coldCheck (wit x).M (wit x).b (wit x).A (wit x).C (wit x).X (wit x).Y = true ∧
      (wit x).M = q-(WideFinal.advance w (x%(q+1)) (x/(q+1))).k -
        (WideFinal.advance w (x%(q+1)) (x/(q+1))).x ∧
      RowCells F i q inc fst w x (wit x)) :
    TableBound i q inc fst w (witnessTable q w wit) := by
  refine tableBound_of_feeCheck i q inc fst w _ hq F ok ?_
  intro x hx act nz
  obtain ⟨hc, hM, cells⟩ := good x hx act nz
  exact ⟨(wit x).M, (wit x).b, (wit x).A, (wit x).C, (wit x).X, (wit x).Y, hc, hM, cells, le_rfl⟩

theorem firstSource_of_witnesses (q : ℕ) (hq : q ≤ 28) (L : Window → ℕ) (F : FeeTable)
    (ok : FeeTableBound gridUnit q false F) (wit : Fin 3 → Window → ℕ → RowWitness)
    (good : ∀ i w, domain q w → ∀ x < (q+1)^2, w.k+w.x+x%(q+1)+x/(q+1) ≤ q →
      digitArrival i q w x ≠ 0 →
      coldCheck (wit i w x).M (wit i w x).b (wit i w x).A (wit i w x).C (wit i w x).X (wit i w x).Y = true ∧
      (wit i w x).M = q-(WideFinal.advance w (x%(q+1)) (x/(q+1))).k -
        (WideFinal.advance w (x%(q+1)) (x/(q+1))).x ∧
      RowCells F i q false true w x (wit i w x))
    (win : windowsAll q (fun w => decide (∀ i : Fin 3,
      2^144 * tableLoop i q w (witnessTable q w (wit i w)) ≤
        L w * vDen gridUnit q w (q-w.k-w.x) 0)) = true) :
    FirstSource q L :=
  firstSource_of_tables q L (fun i w => witnessTable q w (wit i w))
    (fun i w hw => tableBound_of_witnesses i q false true w hq F ok (wit i w) (good i w hw)) win

#print axioms tableBound_of_witnesses
#print axioms firstSource_of_witnesses
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2754LightTableFee

/-! UNTESTED. Digit rows of the tariff from a fee table.  The stored table is the two cold dots against the paired
`tableJ` rows of the fee table `F` (`feeRowTable`); `tableBound_of_feeTable` makes it a `TableBound`, so
`digitRows_of_table` and `digitRows_of_tablePacked` give `DigitRows` from the single numeric dot (or packed check) of the
stored table.  Pure composition.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

def feeRowTable (F : FeeTable) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (x : ℕ) : ℕ :=
  dotsUpper q w (x%(q+1)) (x/(q+1))
    (fun ii jj => tableJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 0 ii jj +
      tableJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 1 ii jj)
    (fun ii jj => tableJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 2 ii jj +
      tableJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 3 ii jj)

theorem feeRowTable_bound (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (hq : q ≤ 28)
    (F : FeeTable) (ok : FeeTableBound gridUnit q inc F) :
    TableBound i q inc fst w (feeRowTable F i q inc fst w) :=
  tableBound_of_feeTable i q inc fst w _ hq F ok fun _ _ _ _ => le_rfl

theorem digitRows_of_fee (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (limit : ℕ) (hq : q ≤ 28)
    (F : FeeTable) (ok : FeeTableBound gridUnit q inc F)
    (dot : 2^144 * (∑ x ∈ range ((q+1)^2),
      if w.k+w.x+x%(q+1)+x/(q+1) ≤ q then digitArrival i q w x * feeRowTable F i q inc fst w x else 0)
      ≤ limit * vDen gridUnit q w (q-w.k-w.x) 0) :
    DigitRows i q inc fst w limit :=
  digitRows_of_table i q inc fst w limit _ (feeRowTable_bound i q inc fst w hq F ok) dot

theorem digitRows_of_feePacked (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (limit : ℕ) (hq : q ≤ 28)
    (F : FeeTable) (ok : FeeTableBound gridUnit q inc F)
    (packed : TablePacked i q w limit (feeRowTable F i q inc fst w)) :
    DigitRows i q inc fst w limit :=
  digitRows_of_tablePacked i q inc fst w limit _ (feeRowTable_bound i q inc fst w hq F ok) packed

#print axioms digitRows_of_fee
#print axioms digitRows_of_feePacked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

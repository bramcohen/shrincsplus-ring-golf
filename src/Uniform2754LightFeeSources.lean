import Uniform2754LightFeeRows
import Uniform2754LightTableWindows

/-! UNTESTED. The first and terminal sources from one fee table.  With the stored table `feeRowTable F` at every
window, `TableBound` holds for every domain window (`feeRowTable_bound`), so `firstSource_of_tables` and
`terminalSource_of_tables` need only the finite window check of the table loop.  Pure composition.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

theorem firstSource_of_fees (q : ℕ) (hq : q ≤ 28) (L : Window → ℕ) (F : FeeTable)
    (ok : FeeTableBound gridUnit q false F)
    (win : windowsAll q (fun w => decide (∀ i : Fin 3,
      2^144 * tableLoop i q w (feeRowTable F i q false true w) ≤
        L w * vDen gridUnit q w (q-w.k-w.x) 0)) = true) :
    FirstSource q L :=
  firstSource_of_tables q L (fun i w => feeRowTable F i q false true w)
    (fun i w _ => feeRowTable_bound i q false true w hq F ok) win

theorem terminalSource_of_fees (q : ℕ) (hq : q ≤ 28) (L : Bool → Window → ℕ) (F : Bool → FeeTable)
    (ok : ∀ h, FeeTableBound gridUnit q h (F h))
    (win : windowsAll q (fun w => decide (∀ (i : Fin 3) (h : Bool),
      2^144 * tableLoop i q w (feeRowTable (F h) i q h false w) ≤
        (L h w / 3999) * vDen gridUnit q w (q-w.k-w.x) 0)) = true) :
    TerminalSource q L :=
  terminalSource_of_tables q L (fun i h w => feeRowTable (F h) i q h false w)
    (fun i h w _ => feeRowTable_bound i q h false w hq (F h) (ok h)) win

#print axioms firstSource_of_fees
#print axioms terminalSource_of_fees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

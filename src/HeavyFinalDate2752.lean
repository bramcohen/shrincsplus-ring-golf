import HeavyFinalSlabs0
import HeavyFinalSlabs1
import HeavyFinalSlabs2

/-!
# Complete `Heavy.finalDate` (`3.4`, all 408 cells)

Discharges the exact `HeavyInputs.finalDate` field at `Uniform2752FinalAssembly2752.lean:46`
via `RouteDigits.Eval.final_of_loads` and the 17 `C5+.3` hoisted per-load slabs.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset Contacts Batch
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Packed
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.RouteDigits.Eval

set_option autoImplicit false

private theorem allLoads_ok : ∀ u : Fin 17,
    checkLoad bare (u.val + 29) (finalCut u) (finalWQ u) = true := by
  intro u
  fin_cases u
  · exact load_29_ok
  · exact load_30_ok
  · exact load_31_ok
  · exact load_32_ok
  · exact load_33_ok
  · exact load_34_ok
  · exact load_35_ok
  · exact load_36_ok
  · exact load_37_ok
  · exact load_38_ok
  · exact load_39_ok
  · exact load_40_ok
  · exact load_41_ok
  · exact load_42_ok
  · exact load_43_ok
  · exact load_44_ok
  · exact load_45_ok

theorem finalDate_closed :
    ∀ k i, i ∈ range 98 → live k i → i + 1 < 46 →
      ∀ j ∈ Ico 36 44, W k (i + 1) * prob (i + 1) (deepAt j k (i + 1)) ≤ dateCap k (i + 1) j :=
  final_of_loads bare valid_bare finalCut finalWQ finalWQ_eq allLoads_ok

#print axioms finalDate_closed
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort

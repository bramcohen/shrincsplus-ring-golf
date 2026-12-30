import Uniform2752LargeFirstReadEdgeScaledArrays
import Uniform2752LargeFirstReadEdgeScaledDirect

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

def rootRate (b : Bool) (j : ℕ) (g : Bool) (s : ℕ) :=
  if b then directRate true g (s-j)
  else 26 * interiorRate g (s-j) + directRate false g (s-j)

theorem rootRate_nn (b : Bool) (j : ℕ) (g : Bool) (s : ℕ) : 0 ≤ rootRate b j g s := by
  unfold rootRate
  split
  · exact directRate_nn _ _ _
  exact add_nonneg (mul_nonneg (by norm_num) (interiorRate_nn _ _)) (directRate_nn _ _ _)

theorem ordinary_rate (j : ℕ) (g : Bool) (v : Interval) :
    headRate v (rootRate false j g v.start) =
      26 * headRate v (interiorRate g (v.start-j)) +
        headRate v (directRate false g (v.start-j)) := by
  unfold headRate rootRate
  split
  · ring
  simp only [Bool.false_eq_true,if_false,add_div,mul_div_assoc]

#print axioms rootRate_nn
#print axioms ordinary_rate
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff

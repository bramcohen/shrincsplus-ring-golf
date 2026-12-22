import Uniform2754IncompleteForestChord
import Uniform2754IncompleteForestRows
import Uniform2754IncompleteForestLevels
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem

open _root_.Uniform2754.GridCalc (forestPrice forest_ok allMarkers)
open Forest

def nodeBill (L b c r : ℕ) (gap : ℤ) (e : ℕ) :=
  Forest.replay L b gap (fun i => (forestPrice 8 e i.1 : ℚ)) c (-1) 0 true r

theorem markBetween {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ 28) (i : ℕ) (small : i < 10) :
    let l := lowerNode r
    let u := upperNode r
    Between (r*(u-l)) (8*(r-1)-r*l) (labelPrice Terminal.grid r i)
      (forestPrice 8 l i : ℚ) (forestPrice 8 u i : ℚ) := by
  dsimp only
  refine ⟨by unfold labelPrice; positivity,by positivity,by positivity,?_⟩
  cases i with
  | zero =>
    have pos : 0 < r*(upperNode r-lowerNode r) := by
      unfold upperNode lowerNode
      split_ifs <;> norm_num <;> omega
    rw [gridZero r lo,zero_pow pos.ne']
    positivity
  | succ i =>
    have e := forest_ok (by omega : 0 < r) (allMarkers lo hi i (by omega))
    dsimp only at e
    change (forestPrice r (r-1) (i+1) : ℚ) ^ _ ≤ _
    simpa only [NNRat.cast_mul,NNRat.cast_pow] using NNRat.coe_le_coe.mpr e

#print axioms markBetween
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

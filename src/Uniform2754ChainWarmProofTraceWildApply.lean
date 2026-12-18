import Uniform2754ChainWarmProofTraceWildMath
import Uniform2754ChainWarmProofTraceWildLift
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

namespace RoundedRates

namespace Fallback
open _root_.Uniform2754.Small.Packed (limb)

open WarmCore.Token
theorem combEq (n k : ℕ) : WarmCore.Token.comb n k = chooseN n k := by
  induction k with
  | zero => rfl
  | succ k h => rw [WarmCore.Token.comb,chooseN,h]

theorem accEq (f : ℕ → ℕ) (k : ℕ) : accumulate f k = addN f k := by
  induction k with
  | zero => rfl
  | succ k h => rw [accumulate,addN,h]

theorem compEq (q l : ℕ) (M : MatrixData) :
    component q l M = compiledRow q 26 M l := by
  simp only [component,compiledRow,accEq,WarmCore.Token.scatter,share,combEq]

theorem evalDot {D : WarmCore.Cube} {M : WarmCore.Token.Ledger}
    (ok : WarmCore.Token.checked D M) {q : ℕ} (hq : q ≤ 28)
    {v : Cached} (grid : WarmCore.Token.correct q M v)
    {w : WarmCore.Row} {out : ℕ} (run : WarmCore.Token.dot q v w out = true)
    (j : ℕ) (hj : j ≤ q) :
    limb large out j = projected q 26 (charges (fromBook D)) w j := by
  have eq (l : ℕ) (hl : l ≤ q) :
      (v l).1 = compiledRow q 26 (WarmCore.Token.packed M) l ∧
      (v l).2 = compiledRow q 26 (totalAt M) l := by
    have g := grid l (by omega)
    simp only [hasRow,Bool.and_eq_true,beq_iff_eq,compEq] at g
    exact ⟨g.1.symm,g.2.symm⟩
  simp only [WarmCore.Token.dot,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    WarmCore.Token.replay,accEq] at run
  rw [←run.1]
  exact fromMatrix ok hq (fun l => (v l).1) (fun l => (v l).2) w
    (fun l h => (eq l h).1) (fun l h => (eq l h).2) run.2 j hj

#print axioms evalDot

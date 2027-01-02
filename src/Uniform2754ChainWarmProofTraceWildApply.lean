import Uniform2754ChainWarmProofTraceWildMath
import Uniform2754ChainWarmProofTraceWildMatrix
import Uniform2754ChainWarmProofTraceWildTable
import Uniform2754ChainWarmProofTraceWildCore
import Uniform2754ChainWarmProofTraceUse
import Uniform2754ChainWarmProofTraceWildVector
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
def fromBook (M : WarmCore.Cube) : Quote := fun l n t j z =>
  Narrow.Carry.ceiling M (l+n) n t j 0 z

theorem oneEq (M : WarmCore.Cube) (l n j t : ℕ) :
    WarmCore.Token.pair (M (l+n) n t) (l+n) j =
      together (fromBook M) l n t j := by
  simp [WarmCore.Token.pair,together,fromBook,Narrow.Carry.ceiling]

theorem hiEq (M : WarmCore.Cube) (l n j t : ℕ) :
    WarmCore.Token.hi (M (l+n) n) (l+n) j t =
      peakN (fun t => together (fromBook M) l n t j) t := by
  induction t with
  | zero => rfl
  | succ t h => rw [WarmCore.Token.hi,peakN,h,oneEq]

theorem blockEq (M : WarmCore.Cube) (l n r k : ℕ) :
    WarmCore.Token.block (M (l+n) n) (l+n) n r k =
    addN (fun j => top (fromBook M) l n j * r^j) k := by
  induction k with
  | zero => rfl
  | succ k h =>
    rw [WarmCore.Token.block,addN,h,hiEq]
    rfl

theorem cachedEq (M : WarmCore.Cube) (l n w m : ℕ)
    (ok : pairOK (M (l+n) n) (l+n) n w m = true) :
    w = Fallback.lane (fromBook M) large l n ∧ m = Fallback.lane (fromBook M) 1 l n := by
  simp only [pairOK,Bool.and_eq_true,beq_iff_eq,WarmCore.Token.lane,blockEq] at ok
  exact ⟨ok.1.symm,ok.2.symm⟩
end

section
theorem priced {D : WarmCore.Cube} {M : WarmCore.Token.Ledger} (ok : WarmCore.Token.checked D M)
    {q : ℕ} (hq : q ≤ 28) :
    cellsOK q 26 (fromBook D) large (WarmCore.Token.packed M) ∧
    cellsOK q 26 (fromBook D) 1 (totalAt M) := by
  constructor
  · intro l n h t
    exact (cachedEq D l n _ _ (WarmCore.Token.receipt ok (h.trans hq) t)).1
  intro l n h t
  exact (cachedEq D l n _ _ (WarmCore.Token.receipt ok (h.trans hq) t)).2

theorem fromMatrix {D : WarmCore.Cube} {M : WarmCore.Token.Ledger} (ok : WarmCore.Token.checked D M)
    {q : ℕ} (hq : q ≤ 28) (v b w : ℕ → ℕ)
    (data : ∀ l ≤ q, v l = compiledRow q 26 (WarmCore.Token.packed M) l)
    (bound : ∀ l ≤ q, b l = compiledRow q 26 (totalAt M) l)
    (fits : weights q b w < large) (j : ℕ) (hj : j ≤ q) :
    limb large (weights q v w) j = projected q 26 (charges (fromBook D)) w j :=
  replayMatrix (assembled (priced ok hq).1 data) (assembled (priced ok hq).2 bound) w fits j hj
end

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

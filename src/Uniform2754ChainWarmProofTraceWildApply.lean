import Uniform2754ChainWarmProofTraceWildMath
import Uniform2754ChainWarmProofTraceFallback
import Uniform2754ChainWarmProofTraceWildTable
import Uniform2754ChainWarmProofTraceWildCore
import Uniform2754ChainWarmProofTraceUse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
open Polynomial _root_.Uniform2754.ChainRimPack
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (Current)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
namespace Forward

namespace RoundedRates

namespace Fallback
open _root_.Uniform2754.Small.Packed (limb)

def lane (V : Quote) (R l n : ℕ) :=
  addN (fun j => top V l n j * R^j) (l+n+1)

def fuse (q k : ℕ) (V : Quote) (w : ℕ → ℕ) (R : ℕ) :=
  addN (fun l => w l * addN (fun h => addN (fun y =>
      if h+y < k then share (q-l) h y * lane V R l (h+y) else 0)
      (q-l-min (q-l) 2+1)) (min (q-l) 2+1)) (q+1)

theorem laneEq (V : Quote) (R l n q : ℕ) (h : l+n ≤ q) :
    lane V R l n = ∑ j ∈ range (q+1),if j ≤ l+n then top V l n j * R^j else 0 := by
  rw [←sum_filter]
  have sub : (range (q+1)).filter (fun j => j ≤ l+n) = range (l+n+1) := by
    ext j;simp only [mem_filter,mem_range];omega
  rw [sub,lane,addEq]

theorem fuseEq (q k : ℕ) (V : Quote) (w : ℕ → ℕ) (R : ℕ) :
    fuse q k V w R = vec R (q+1) (projected q k (charges V) w) := by
  simp only [fuse,addEq,vec,projected,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  rw [mem_range] at hl
  rw [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro h hh
  rw [mem_range] at hh
  rw [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [mem_range] at hy
  rw [laneEq V R l (h+y) q (by omega)]
  by_cases a : h+y<k
  · simp only [if_true,a,true_and,mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [charges,top,peakEq,together,share,chooseEq,bandWeight]
    split <;> simp [mul_assoc]
  simp [a]

theorem direct (q k : ℕ) (V : Quote) (w : ℕ → ℕ) (R : ℕ)
    (good : fuse q k V w 1 < R) (j : ℕ) (hj : j≤q) :
    limb R (fuse q k V w R) j = projected q k (charges V) w j := by
  rw [fuseEq,limb,←_root_.Alias29.Radix.field]
  refine _root_.Alias29.Radix.extract R (by omega) (q+1) _ ?_ j (by omega)
  intro i hi
  rw [fuseEq,vec] at good
  simp only [one_pow,mul_one] at good
  exact lt_of_le_of_lt (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)) good
end Fallback
end RoundedRates
end Forward
end

section
namespace Forward

namespace RoundedRates

namespace Fallback
open _root_.Uniform2754.Small.Packed (limb)

abbrev MatrixData := ℕ → ℕ → ℕ
def compiledRow (q k : ℕ) (M : MatrixData) (l : ℕ) :=
  addN (fun h => addN (fun y =>
      if h+y < k then share (q-l) h y * M l (h+y) else 0)
      (q-l-min (q-l) 2+1)) (min (q-l) 2+1)

def cellsOK (q k : ℕ) (V : Quote) (R : ℕ) (M : MatrixData) :=
  ∀ l n, l+n ≤ q → n < k → M l n = lane V R l n

def weights (q : ℕ) (v w : ℕ → ℕ) := addN (fun l => w l * v l) (q+1)
def ready (q k : ℕ) (V : Quote) (R : ℕ) (v : ℕ → ℕ) :=
  ∀ l ≤ q, v l = compiledRow q k (lane V R) l

theorem assembled {q k R : ℕ} {V : Quote} {M : MatrixData} {v : ℕ → ℕ}
    (ok : cellsOK q k V R M) (rows : ∀ l ≤ q,v l=compiledRow q k M l) :
    ready q k V R v := by
  intro l hl
  rw [rows l hl]
  simp only [compiledRow,addEq]
  apply sum_congr rfl
  intro h hh
  rw [mem_range] at hh
  apply sum_congr rfl
  intro y hy
  rw [mem_range] at hy
  by_cases small : h+y<k
  · rw [ok l (h+y) (by omega) small]
  simp [small]

theorem weightsEq {q k R : ℕ} {V : Quote} {v : ℕ → ℕ}
    (ok : ready q k V R v) (w : ℕ → ℕ) :
    weights q v w = fuse q k V w R := by
  rw [weights,fuse,addEq,addEq]
  apply sum_congr rfl
  intro l hl
  rw [ok l (Nat.lt_succ_iff.mp (mem_range.mp hl))]
  rfl

theorem replayMatrix {q k R : ℕ} {V : Quote} {data bound : ℕ → ℕ}
    (ok : ready q k V R data) (safe : ready q k V 1 bound) (w : ℕ → ℕ)
    (fits : weights q bound w < R) (j : ℕ) (hj : j ≤ q) :
    limb R (weights q data w) j = projected q k (charges V) w j := by
  rw [weightsEq ok]
  rw [weightsEq safe] at fits
  exact direct q k V w R fits j hj
end Fallback
end RoundedRates
end Forward
end

section
namespace Forward

namespace RoundedRates

namespace Fallback
open _root_.Uniform2754.Small.Packed (limb)

open WarmCore.Token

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
end Fallback
end RoundedRates
end Forward
end

section
namespace Forward

namespace RoundedRates

namespace Fallback
open _root_.Uniform2754.Small.Packed (limb)

open WarmCore.Token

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
end Fallback
end RoundedRates
end Forward
end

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
end Fallback
end RoundedRates
end Forward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight

import Uniform2754ChainWarmProofTraceWildVector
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

#print axioms replayMatrix

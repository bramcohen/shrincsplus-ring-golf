import Uniform2754LightRows
import Uniform2754LightBroadMatrix
import Uniform2754ChainRadiusProofJointShiftLightLink

/-! UNTESTED. Transfer a light row check on supplied matrix words to the
sliced word used by the transition. The broad case covers six and seven
arrivals and has a different radix at both levels. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open scoped Classical
noncomputable section

namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Paired.RapidRank

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000

def rowWords7 (u b : ℕ) (i seen : Bool) : _root_.Uniform2754.LightRows.Words := fun e l h t =>
  let x := widthAt (kindAt u b)
  let y := blockAt (kindAt u b)
  if e+l ≤ 5 then
    _root_.Uniform2754.LightMode.modeMatrixN x y e l (2^512) (2^14848) (28-e-l) i seen h t.val
  else
    _root_.Uniform2754.LightMode.broadMatrixN x y e l (2^768) (2^22272) (28-e-l) i seen h t.val

def rowLane7 (u b k : ℕ) (i seen : Bool) (n e j : ℕ) : ℕ :=
  let size := k+n+1
  let group := j / size
  slicedWord 5 u b k e (n-e) (j % size) i seen (decide (group / 4 = 1))
    ⟨group % 4, Nat.mod_lt _ (by decide)⟩

theorem rowLane7_eq (u b k : ℕ) (i seen : Bool) (n e : ℕ) (he : e ≤ n)
    (M : _root_.Uniform2754.LightRows.Words) (words : ∀ h t, M e (n-e) h t = rowWords7 u b i seen e (n-e) h t) :
    _root_.Uniform2754.LightRows.lane M k e (n-e) = rowLane7 u b k i seen n e := by
  funext j
  unfold _root_.Uniform2754.LightRows.lane rowLane7
  dsimp only
  rw [words, slicedWord_light]
  unfold rowWords7
  by_cases hn : n ≤ 5 <;> simp [Nat.add_sub_of_le he, hn, natRead]

theorem rows_of_checkAt (q bits cap u b k : ℕ) (i seen : Bool) (M : _root_.Uniform2754.LightRows.Words) (row : ℕ → ℕ)
    (words : ∀ n, k+n ≤ q → ∀ e ≤ n, ∀ h t,
      M e (n-e) h t = rowWords7 u b i seen e (n-e) h t)
    (ok : _root_.Uniform2754.LightRows.checkAt q bits cap M row k = true)
    (n : ℕ) (hn : k+n ≤ q) (e : ℕ) (he : e < n+1) :
    row ((q+1)*n+e) = _root_.Uniform2754.LightRows.packedAt bits ((k+n+1)*8) (rowLane7 u b k i seen n e) ∧
    _root_.Uniform2754.LightCost.sumTo (rowLane7 u b k i seen n e) ((k+n+1)*8) ≤ cap := by
  unfold _root_.Uniform2754.LightRows.checkAt at ok
  have h := List.all_eq_true.mp ok n (List.mem_range.mpr (by omega))
  have test := List.all_eq_true.mp h e (List.mem_range.mpr he)
  have le : e ≤ n := by omega
  simpa only [Bool.and_eq_true, decide_eq_true_eq,
    rowLane7_eq u b k i seen n e le M (words n hn e le)] using test

theorem rows7_of_check (u b k : ℕ) (i seen : Bool) (M : _root_.Uniform2754.LightRows.Words) (row : ℕ → ℕ)
    (words : ∀ n, k+n ≤ 7 → ∀ e ≤ n, ∀ h t,
      M e (n-e) h t = rowWords7 u b i seen e (n-e) h t)
    (ok : _root_.Uniform2754.LightRows.check M row k = true)
    (n : ℕ) (hn : k+n ≤ 7) (e : ℕ) (he : e < n+1) :
    row (8*n+e) = _root_.Uniform2754.LightRows.packed ((k+n+1)*8) (rowLane7 u b k i seen n e) ∧
    _root_.Uniform2754.LightCost.sumTo (rowLane7 u b k i seen n e) ((k+n+1)*8) ≤ 2^152 :=
  rows_of_checkAt 7 448 (2^152) u b k i seen M row words ok n hn e he

#print axioms rows_of_checkAt
#print axioms rowLane7_eq
#print axioms rows7_of_check
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

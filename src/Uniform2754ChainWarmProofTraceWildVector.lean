import Uniform2754ChainWarmProofTraceFallback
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

#print axioms direct

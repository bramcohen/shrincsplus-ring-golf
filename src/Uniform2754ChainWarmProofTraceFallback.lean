import Uniform2754ChainWarmProofTraceRounded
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

def addN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addN f n + f n

def peakN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (peakN f n) (f n)

def chooseN (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => chooseN n k * (n-k) / (k+1)

theorem addEq (f : ℕ → ℕ) (n : ℕ) : addN f n = ∑ j ∈ range n,f j := by
  induction n with
  | zero => simp [addN]
  | succ n h => rw [addN,h,sum_range_succ]

theorem peakEq (f : ℕ → ℕ) (n : ℕ) : peakN f n = (range n).sup f := by
  induction n with
  | zero => simp [peakN] <;> rfl
  | succ n h => rw [peakN,h,range_add_one,sup_insert];exact max_comm _ _

theorem chooseEq (n k : ℕ) : chooseN n k = n.choose k := by
  induction k with
  | zero => simp [chooseN]
  | succ k h =>
    rw [chooseN,h,← Nat.choose_succ_right_eq,Nat.mul_div_cancel]
    omega

def top (V : Quote) (l n j : ℕ) :=
  peakN (fun t => V l n t j false + V l n t j true) (n+1)

def share (n h y : ℕ) :=
  chooseN (min n 2) h * 4^h * (chooseN (n-min n 2) y * 2^y)

def projection (q k : ℕ) (V : Quote) (w : ℕ → ℕ) (j : ℕ) :=
  addN (fun l => addN (fun h => addN (fun y =>
      if h+y < k ∧ j ≤ l+(h+y) then w l * share (q-l) h y * top V l (h+y) j else 0)
      (q-l-min (q-l) 2+1)) (min (q-l) 2+1)) (q+1)

theorem projEq (q k : ℕ) (V : Quote) (w : ℕ → ℕ) (j : ℕ) :
    projection q k V w j = projected q k (charges V) w j := by
  simp only [projection,projected,addEq,top,peakEq,charges,share,bandWeight,chooseEq,together]

#print axioms projEq

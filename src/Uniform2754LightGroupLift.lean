import Uniform2754LightGroupSide

/-! UNTESTED. At fixed offset r, the two menu sizes always sum
to D+s+r. Scale once after the dot product. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
open _root_.Uniform2754.LightCost (sumTo)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FeeArrays

def rawEntry (s r a h e j : ℕ) (F G : Side) :=
  let big := decide (12 < a ∨ 12 < e)
  (F big a h * h.choose r) * (G big e j * (e-s).descFactorial r)

def rawDot (D j s r : ℕ) (F G : Side) :=
  loop (fun a => loop (fun h =>
    let e := D-a+s+r
    let i := j-(h-r)
    if r ≤ h ∧ i ≤ e then rawEntry s r a h e i F G else 0)
      (min a (r+j)+1)) (D+1)

theorem rawDot_eq (q D j s r : ℕ) (F G : Side) (hd : D+s ≤ q) :
    raiseTicket (2*q) (D+s+r) (rawDot D j s r F G) = ticketDot q D j s r F G := by
  simp only [raiseTicket, rawDot, ticketDot, loopEq, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  refine Eq.trans ?_ (sum_subset (range_mono (Nat.succ_le_succ (min_le_left a (r+j)))) ?_)
  · refine sum_congr rfl fun h hh => ?_
    rw [mem_range] at hh
    have small : h-r ≤ j := by omega
    simp only [small, true_and]
    split
    · rename_i ok
      have ex : 2*q-(D+s+r) = (q-a)+(q-(D-a+s+r)) := by omega
      simp only [entry, rawEntry, raiseTicket, ex, pow_add]
      ac_rfl
    · exact zero_mul _
  · intro h hh out
    rw [mem_range] at hh out
    exact if_neg (by omega)

def contraction (q D j s : ℕ) (F G : Side) :=
  loop (fun r => raiseTicket (2*q) (D+s+r) (rawDot D j s r F G)) (D+1)

theorem contraction_eq (q D j s : ℕ) (F G : Side) (hd : D+s ≤ q) :
    contraction q D j s F G =
      ∑ B ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range (q+1),
        sparseCell q D j s r B (F B.high) (G B.high) := by
  rw [contraction, loopEq, Finset.sum_comm (s := ([.short,.early,.late] : List Region).toFinset)]
  have le : D ≤ q := by omega
  refine Eq.trans ?_ (sum_subset (range_mono (Nat.succ_le_succ le)) ?_)
  · refine sum_congr rfl fun r _ => ?_
    exact (rawDot_eq q D j s r F G hd).trans (ticketDot_eq q D j s r F G le)
  · intro r _ out
    rw [mem_range] at out
    rw [← ticketDot_eq q D j s r F G le]
    simp only [ticketDot, loopEq]
    refine sum_eq_zero fun a ha => sum_eq_zero fun h hh => ?_
    rw [mem_range] at ha hh
    exact if_neg (by omega)

#print axioms contraction_eq
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

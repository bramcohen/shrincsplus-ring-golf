import Uniform2754LightGroupFees

/-! UNTESTED. Both ticket lookups use the big table precisely when
one of the two menu sizes exceeds twelve. -/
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

abbrev Side := Bool → ℕ → ℕ → ℕ

def entry (q s r a h e j : ℕ) (F G : Side) :=
  let big := decide (12 < a ∨ 12 < e)
  (raiseTicket q a (F big a h) * h.choose r) *
    (raiseTicket q e (G big e j) * (e-s).descFactorial r)

theorem entry_eq (q s r a h e j : ℕ) (F G : Side) (ha : r ≤ a) (he : s+r ≤ e) :
    entry q s r a h e j F G =
      ∑ B ∈ ([.short,.early,.late] : List Region).toFinset,
        (raiseTicket q a (F B.high a h) * leftWeight B r a h) *
        (raiseTicket q e (G B.high e j) * rightWeight B s r e j) := by
  have split12 (x : ℕ) : 12 < x ∧ ¬ x ≤ 12 ∨ ¬ 12 < x ∧ x ≤ 12 := by omega
  rcases split12 a with ⟨l, l'⟩ | ⟨l, l'⟩ <;>
    rcases split12 e with ⟨t, t'⟩ | ⟨t, t'⟩ <;>
    simp [entry, leftWeight, rightWeight, Region.left, Region.right, Region.high,
      ha, he, l, l', t, t']

def ticketDot (q D j s r : ℕ) (F G : Side) :=
  loop (fun a => loop (fun h =>
    let e := D-a+s+r
    let i := j-(h-r)
    if r ≤ h ∧ h-r ≤ j ∧ i ≤ e then entry q s r a h e i F G else 0)
      (a+1)) (D+1)

theorem ticketDot_eq (q D j s r : ℕ) (F G : Side) (hd : D ≤ q) :
    ticketDot q D j s r F G =
      ∑ B ∈ ([.short,.early,.late] : List Region).toFinset,
        sparseCell q D j s r B (F B.high) (G B.high) := by
  simp only [ticketDot, sparseCell, loopEq]
  rw [Finset.sum_comm (s := ([.short,.early,.late] : List Region).toFinset)]
  refine Eq.trans ?_ (sum_subset (range_mono (Nat.succ_le_succ hd)) ?_)
  · refine sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm (s := ([.short,.early,.late] : List Region).toFinset)]
    refine sum_congr rfl fun h hh => ?_
    rw [mem_range] at ha hh
    have ad : a ≤ D := by omega
    by_cases ok : r ≤ h ∧ h-r ≤ j ∧ j-(h-r) ≤ D-a+s+r
    · simp only [ad, true_and, if_pos ok]
      exact entry_eq _ _ _ _ _ _ _ _ _ (by omega) (by omega)
    · simp only [ad, true_and, if_neg ok, sum_const_zero]
  · intro a _ ha
    rw [mem_range] at ha
    have bad : ¬ a ≤ D := by omega
    simp [bad]

#print axioms ticketDot_eq
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

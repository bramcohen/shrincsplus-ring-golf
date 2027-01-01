import FaceWide
import SiblingWide
import RepairCap
namespace Short2755.Primary.FullGuard
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Shared RateAudit Finset RootGame.AllRows TrioCross
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure
open Trio.Track.Sibling TrioCross.Extensions Window.Latest
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
attribute [local irreducible] twinAllowance

def retainedElse (i : Fin 31) :=
  twinAllowance i + (TrioCross.amount i (fun b r => TrioCross.Extensions.part i b r together) +
    TrioCross.amount i (fun b r => TrioCross.Extensions.part i b r late) + TrioCross.amount i (TrioCross.Extensions.rest i))

theorem oneRow (i : Fin 31) (hi : i ∈ range13) :
    interactions i ≤ retainedElse i + markFeeFace i := by
  obtain ⟨hl,hq⟩ := range13width _ hi
  have hu : i.val < 13 := (mem_filter.mp hi).2
  rw [←exactInteractions,splitInteractions,retainedElse,add_assoc]
  apply add_le_add (twinUpperWide i hl (by omega))
  rw [show keep = lawTrim from rfl]
  exact (chargeRowFace i hl (by unfold Window.WideLoad; omega)).trans (add_le_add (amountCover i) le_rfl)

#print axioms oneRow
theorem markAll : (∑ i ∈ range13, markFeeFace i) ≤ 918174429/10^12 := by decide +kernel

theorem retainedBound :
    (∑ i ∈ range13, interactions i) ≤ (∑ i ∈ range13, retainedElse i) + 918174429/10^12 := by
  apply (sum_le_sum oneRow).trans
  rw [sum_add_distrib]
  exact add_le_add le_rfl markAll

#print axioms retainedBound
def repaired (i : Fin 31) :=
  TrioCross.amount i (cappedCross i) + TrioCross.amount i (selfPrice i)

theorem repairOne (i : Fin 31) : TrioCross.amount i (cheaper i) ≤ repaired i := by
  unfold repaired TrioCross.amount
  rw [←mul_add,←umean_add]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  apply ShrincsGolfCandidate.CodeW.umean_mono
  intro b
  rw [←ShrincsGolfCandidate.CodeW.umean_add]
  exact ShrincsGolfCandidate.CodeW.umean_mono fun r => cappedBound i b r

#print axioms repairOne
theorem extensions :
    (∑ i ∈ range13, interactions i) + (∑ i ∈ range13, TrioCross.amount i (cheaper i)) ≤
      ((∑ i ∈ range13, retainedElse i) + 918174429/10^12) + (∑ i ∈ range13, repaired i) :=
  add_le_add retainedBound (sum_le_sum fun i _ => repairOne i)

#print axioms markAll
#print axioms extensions
end
end Short2755.Primary.FullGuard

import RepairGroups
import WideLedger
namespace Short2755.Primary.FullGuard
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

open Trio (Phys dest directNN number)
open TrioCross (amount lost)
open Shared
variable (i : Fin 31) (B : Fin (load i) → Rank.Path) (R : Matrix (load i))

def groupedCross :=
  let f := delta i B R
  let g := fun q => 2 * trimmed i B R q
  (sameGroup i B f f + sameGroup i B f g +
    (differentGroup i B f f + differentGroup i B f g)) / (4*d .equal)
theorem groupsExact : repairCross i B R = groupedCross i B R := by
  unfold repairCross groupedCross
  simp only [groupAway,if_true,Bool.false_eq_true,if_false,add_div]

def selfPrice :=
  repairSelf i B (Trio.full i B R) (TrioRepair.allowed i B R) +
  repairSelf i B (TrioRepair.allowed i B R) (Trio.direct i B R)

def cappedCross := min (groupedCross i B R) (max 0 (lost i B R - selfPrice i B R))

theorem cappedLE : cappedCross i B R ≤ repairCross i B R := by
  rw [groupsExact]
  exact min_le_left _ _

theorem cappedBound : cheaper i B R ≤ cappedCross i B R + selfPrice i B R := by
  rw [←sub_le_iff_le_add]
  apply le_min
  · rw [←groupsExact,sub_le_iff_le_add,selfPrice,←add_assoc]
    exact repairSplit i B R
  · exact (sub_le_sub (min_le_left _ _) le_rfl).trans (le_max_right _ _)

def cappedLedger :=
  if 16 ≤ load i ∧ load i ≤ 18 then
    TrioCross.amount i (cappedCross i) + earlyRepair i + lateRepair i
  else TrioCross.amount i (cheaper i)
theorem sandwich :
    TrioCross.amount i (cheaper i) ≤ cappedLedger i ∧ cappedLedger i ≤ repairLedger i := by
  unfold cappedLedger repairLedger
  split
  · constructor
    · unfold earlyRepair lateRepair TrioCross.amount
      rw [←mul_add,←mul_add,←umean_add,←umean_add]
      apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
      apply umean_mono
      intro Y
      rw [←umean_add,←umean_add]
      exact umean_mono fun S => by rw [add_assoc]; exact cappedBound i Y S
    · exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (umean_mono fun Y =>
        umean_mono fun S => cappedLE i Y S) (Cells.nonneg _ _)) le_rfl) le_rfl
  · exact ⟨le_rfl,le_rfl⟩
#print axioms sandwich
end
end Short2755.Primary.FullGuard

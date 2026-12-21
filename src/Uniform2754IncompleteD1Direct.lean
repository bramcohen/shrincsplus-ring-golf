import Uniform2754IncompleteD1Exact

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

/-- Exact moments of the stopped history distribution. -/
def moments (j : Fin 44) (k : Fin 3) (i : Fin 28) (d : ℕ) : ℚ≥0 :=
  let a := Layout.allRows j k (Nat.succ_pos i.val)
  ⟨a.moment d,a.momentNN d⟩

theorem stored (j : Fin 44) (k : Fin 3) (i : Fin 28) :
    Layout.Stored j k (Nat.succ_pos i.val) (moments j k i) := by
  intro d _
  exact (Layout.allMoment j k (Nat.succ_pos i.val) d).symm.le

abbrev Plans := (j : Fin 44) → (k : Fin 3) → (i : Fin 28) →
  Plan (j.val+1) (i.val+1) (Layout.minAge k (j.val+1))

def rows (p : Plans) : GapData :=
  fun j k i => (p j k i).row (moments j k i)

theorem exactPaid (p : Plans) : Paid (rows p) := by
  apply paidOfStarts (D := rows p) (fun _ _ _ _ _ => ⟨rfl,rfl⟩) (fun j _ k i _ => stored j k i)
  intro j _ k i lo s _
  exact ⟨Layout.minAge k (j.val+1),le_rfl,(p j k i).checked (moments j k i) lo i.isLt (s+1) (Nat.succ_pos _)⟩

def Within (p : Plans) : Prop :=
  ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 4 ≤ i.val+1 →
    Load.commonPrice k i * incompleteQuote (rows p) j k i * 10^6 ≤
      (_root_.Uniform2754.D1.cells i j k : ℚ) / 10^8

theorem direct (p : Plans) (check : Within p) : totalCost gapRows ≤ 50813 / 100 := by
  apply budget (exactPaid p)
  refine _root_.Uniform2754.D1.totalCells
    (fun i j k => Load.commonPrice k i * served (incompleteQuote (rows p)) j k i) ?_
  intro i j k
  unfold served
  split
  · rename_i h
    exact check i j k h.1 h.2
  rw [mul_zero,zero_mul]
  positivity

#print axioms exactPaid
#print axioms direct
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

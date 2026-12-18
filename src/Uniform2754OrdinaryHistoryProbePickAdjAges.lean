import Uniform2754OrdinaryHistoryProbePickAdjCohort
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Signed

open Paired Paired.History2754Arrival
variable {H : Type} [DecidableEq H] {u b : ℕ} {g : H → Status}


theorem nextDark {w k i r : ℕ} {m : Bool} (recent : b-w ≤ 1) :
    (Status.released w k r m).rate u b i=0 := by simp [Status.rate,enter,recent]

theorem twoLate (h : regularSend g) {j : H} {w k i r : ℕ} {m : Bool}
    (e : g j=.released w k r m) (age : b-w=2) (early : i<2) :
    (g j).rate u b i=0 := by
  have notFour : premium r m ≠ 4 := by
    cases m
    · simp [premium]
    rcases h j w k r e with rfl|rfl <;> decide
  rw [e]
  simp [Status.rate,enter,age,early,notFour]

theorem unitOld {w k i r : ℕ} {m : Bool} (age : 4 ≤ b-w) :
    (Status.released w k r m).rate u b i=(1:ℚ)/4096 := by
  simp [Status.rate,enter,show ¬ b-w ≤ 1 by omega,show b-w ≠ 2 by omega,
    show b-w ≠ 3 by omega]

theorem oldGuard {w k r : ℕ} {m : Bool} (old : w ≤ 7) :
    (Status.released w k r m).guardRate=(1:ℚ)/2048 := by
  simp [Status.guardRate,Paired.guard,show ¬ 11-w ≤ 1 by omega,show 11-w ≠ 2 by omega,
    show 11-w ≠ 3 by omega]

#print axioms twoLate
#print axioms oldGuard
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

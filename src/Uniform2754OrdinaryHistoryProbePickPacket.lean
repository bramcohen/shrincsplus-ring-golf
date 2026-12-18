import Uniform2754OrdinaryHistoryProbePickFlatMap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness
variable {D : Type} [Fintype D] 
abbrev Job (D H : Type) := (D ↪ H) → Wide.History2754.Plan H → Gain H

def packet (r : H → Choice) (b : H → Run) (A B : Chart) (f : Job D H)
    (y : Named D A.D B.D r b) :=
  ∑ z ∈ Fintype.piFinset A.menu,∑ t ∈ Fintype.piFinset B.menu,
    f (front r b y).1 (writeAt (front r b y).2 z) (writeAt (back r b y) t)

theorem jointRoles (r : H → Choice) (b : H → Run) (A B : Chart) (f : Job D H) :
    (∑ v ∈ available D (common r b), actual (openOwners (Witness.block (univ.image v) r) b)
      (fun p => actual (eligibleLate b) (f v p) B) A)
    = ∑ y : Named D A.D B.D r b,packet r b A B f y := by
  rw [← show _ = ∑ y : Named D A.D B.D r b,packet r b A B f y from
    labeledOwners r b (fun (v : D ↪ H) (u : A.D ↪ H) (t : B.D ↪ H) =>
      ∑ z ∈ Fintype.piFinset A.menu,∑ a ∈ Fintype.piFinset B.menu,
      f v (writeAt u z) (writeAt t a))]
  apply sum_congr rfl
  intro v _
  unfold actual roleSum
  apply sum_congr rfl
  intro u _
  rw [sum_comm]

#print axioms jointRoles
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

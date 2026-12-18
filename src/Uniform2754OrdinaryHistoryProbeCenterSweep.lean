import Uniform2754OrdinaryHistoryProbeCenterSilent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N T : Type} [Fintype N] [DecidableEq N] [Fintype T] [Fintype J] [DecidableEq J]
    (j0 : J) (v : J → ℚ) (S : Finset Probe)

def margin (w : Path) (r : Ranks J) (U : Finset Probe) :=
  -2036+2048*Signed.avoid (recorded w r S) (homogeneous j0 v w) U

theorem expand (w : Path) (r : Ranks J) (Q : Finset Probe) (k : ℕ) :
    diff (moment j0 v (recorded w r S) Q) k =
      ∑ U ∈ Q.powerset,(-1:ℚ)^U.card * margin j0 v S w r U ^ k := by
  have dark : recorded w r S (none,j0) = ∅ :=
    subset_empty.mp ((recordsIn w r S none j0).trans (scope (recordsFit w S)).dark.le)
  exact powerDiff (recorded w r S) (none,j0) dark (homogeneous j0 v w) Q k

def sweep (w : Path) (r : Ranks J) (c : N → PhysicalRanks.Column) (j : N → J) (k : ℕ) :=
  ∑ U ∈ S.powerset,(∏ i,((silentWords r S c j w U i).card:ℚ)) *
    ((-1:ℚ)^U.card * margin j0 v S w r U ^ k)

theorem reduceDiff (m : T → ℚ) (target : T → Path) (ranks : T → Ranks J)
    (c : T → N → PhysicalRanks.Column) (j : T → N → J)
    (C : ∀ t,N → Row p (target t)) (k : ℕ) :
    diff (fun i => ∑ t,∑ b,m t * total (C t) *
      moment j0 v (recorded (target t) (ranks t) S)
        (rest (ranks t) S (c t) (j t) (target t) b) i) k =
      ∑ t,m t * total (C t) * sweep j0 v S (target t) (ranks t) (c t) (j t) k := by
  have h := mixSum (T:=T × (N → Word)) (List.replicate k (-2036,2048))
    (fun z => m z.1 * total (C z.1))
    (fun z => moment j0 v (recorded (target z.1) (ranks z.1) S)
      (rest (ranks z.1) S (c z.1) (j z.1) (target z.1) z.2)) 0
  simp only [Fintype.sum_prod_type] at h
  refine h.symm.trans ?_
  apply sum_congr rfl
  intro t _
  rw [←mul_sum]
  congr 1
  change (∑ b,diff (moment j0 v (recorded (target t) (ranks t) S)
    (rest (ranks t) S (c t) (j t) (target t) b)) k) = _
  simp_rw [expand]
  exact centerSweep (ranks t) S (c t) (j t) (target t) _
#print axioms reduceDiff
end Center
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

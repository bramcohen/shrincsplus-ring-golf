import Uniform2754OrdinaryHistoryProbeRimBuckets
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

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)


def rateValue (r : ℚ) (w : Path) (k : ℕ) (e : Key) :=
  silent ranks c j w e * (1-12*r+r*continuation v ranks w e)^k

variable [DecidableEq J] (j0 : J)

theorem avoidRate (r : ℚ) (w : Path) (Q : Finset Probe) (k : ℕ) :
    Signed.mix (List.replicate k (1-2048*r,2048*r))
      (moment j0 v (recorded w ranks S) Q) 0 =
    ∑ U ∈ Q.powerset,(-1:ℚ)^U.card * (1-12*r+r*Center.margin j0 v S w ranks U)^k := by
  have dark : recorded w ranks S (none,j0) = ∅ :=
    subset_empty.mp ((recordsIn w ranks S none j0).trans (scope (recordsFit w S)).dark.le)
  have h := Signed.collect (recorded w ranks S) (none,j0) dark (homogeneous j0 v w)
    (List.replicate k (1-2048*r,2048*r)) Q
  rw [List.map_replicate,Signed.iid] at h
  simp only [adjustAvoid _ _ dark] at h
  refine h.symm.trans ?_
  apply sum_congr rfl
  intro U _
  unfold Center.margin
  ring

#print axioms avoidRate
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

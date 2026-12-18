import Uniform2754OrdinaryHistoryProbeRimMean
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



variable [DecidableEq N]

theorem pairedMean (r : ℚ) (w : Path) (k : ℕ) (S : Finset Probe) :
    (∑ d : N → Draw J, drawMass v d * paired w S
      (rateValue v ranks (fun i => (d i).1) (fun i => (d i).2) r w k)) =
    paired w S (meanRate v ranks r w (Fintype.card N) k) := by
  simp_rw [←pairs,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [←expected (N:=N),mul_sum]
  apply sum_congr rfl
  intro d _
  rw [mul_left_comm]
#print axioms pairedMean
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

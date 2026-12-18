import Uniform2754OrdinaryHistoryProbeRimTicket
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


def census (w : Path) (S : Finset Probe) := S.powerset.image (ticket w)

def weight (w : Path) (S : Finset Probe) (e : Key) : ℚ :=
  ∑ D ∈ S.powerset with ticket w D = e, (-1:ℚ)^D.card

def grouped (S : Finset Probe) (w : Path) (k : ℕ) :=
  ∑ e ∈ census w S,weight w S e * value v ranks c j w k e

variable [DecidableEq J] (j0 : J)

theorem reduce (tot : ∑ i,v i=1) (w : Path) (need : ∀ q ∈ S,required q) (k : ℕ) :
    Center.sweep j0 v S w ranks c j k = grouped v ranks c j S w k := by
  rw [sweepEq v ranks c j j0 tot w need,evaluated v ranks c j w need,
    ←sum_fiberwise_of_maps_to (show ∀ x ∈ S.powerset,ticket w x ∈ census w S from
      fun x h => mem_image_of_mem _ h)]
  apply sum_congr rfl
  intro e _
  rw [weight,sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [(mem_filter.mp hd).2]

#print axioms reduce
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

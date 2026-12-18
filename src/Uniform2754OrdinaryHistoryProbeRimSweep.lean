import Uniform2754OrdinaryHistoryProbeRimRecover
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

def directMargin (S : Finset Probe) (w : Path) (D : Finset Probe) :=
  12 - tally v ranks S w (decode D) (final D) 36 8 (fun _ => 0)

def swept (S : Finset Probe) (w : Path) (k : ℕ) :=
  ∑ D ∈ S.powerset,survive ranks S w c j D *
    ((-1:ℚ)^D.card * directMargin v ranks S w D ^ k)

variable [DecidableEq J] (j0 : J)

theorem margin (tot : ∑ i,v i=1) (w : Path) (need : ∀ q ∈ S,required q) (h : R ⊆ S) :
    Center.margin j0 v S w ranks R = directMargin v ranks S w R := by
  have p := total v ranks j0 tot w (decode R) (admissible h) (final R) (endOnly R)
  rwa [recovered need h] at p

theorem sweepEq (tot : ∑ i,v i=1) (w : Path) (need : ∀ q ∈ S,required q) (k : ℕ) :
    Center.sweep j0 v S w ranks c j k = swept v ranks c j S w k := by
  apply sum_congr rfl
  intro D hD
  rw [margin v ranks j0 tot w need (mem_powerset.mp hD)] <;> rfl
#print axioms sweepEq
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

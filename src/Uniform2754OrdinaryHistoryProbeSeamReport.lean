import Uniform2754OrdinaryHistoryProbeSeamColumn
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
abbrev Point := Fin 10 × Site
abbrev Pattern (p : Point) := PhysicalRanks.Column × (Fin (8-p.1.val) → Bool)
abbrev Atom (R : Finset Point) := Σ x : R,Pattern x.val
abbrev Report (R : Finset Point) := Option (Atom R)
def selectedSite (a : Path) (c : PhysicalRanks.Column) (r : Point) :=
 extendedSite a c (36+r.1.val)=r.2
def report (R : Finset Point) (a : Path) (c : PhysicalRanks.Column) : Report R :=
 if h : ∃ x : R,selectedSite a c x.val then
    some ⟨h.choose,c,tailBits a h.choose.val.1.val⟩ else none
variable {R : Finset Point} {a : Path} {c : PhysicalRanks.Column} {r : Atom R}
variable {X : Type} {p : X → Path} {w : Path} {U : Finset X} {A : Bool → ℚ}
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

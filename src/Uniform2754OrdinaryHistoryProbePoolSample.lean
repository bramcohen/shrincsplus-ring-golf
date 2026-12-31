import Uniform2754OrdinaryHistoryProbePoolCoordinates
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
local instance sampleProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] {v : J → ℚ} {rho sigma : Ranks J}
 {B : Finset Probe}
omit [Fintype J] in
abbrev UnitRank := Fin 2025
abbrev Col := PhysicalRanks.Column
abbrev Routing (J : Type) := List Bool → List Bool → Col → UnitRank → UnitRank → Ranks J
structure Aligned (d : Targets J) (v : J → ℚ)
  (r : List Bool → List Bool → Col → UnitRank → UnitRank → Ranks J) : Prop where
 front : ∀ y ∈ Seam.Tree.words 4,∀ z ∈ Seam.Tree.words 4,∀ c,bits (d.last y z c) 36 4=y
 back : ∀ y ∈ Seam.Tree.words 4,∀ z ∈ Seam.Tree.words 4,∀ c,bits (d.last y z c) 40 4=z
 helper : ∀ y z c i j,helperLaw v (r y z c i j)
 low : ∀ y z c i j,four (r y z c i j).goal 36=digitsLast i.val
 high : ∀ y z c i j,four (r y z c i j).goal 40=digitsLast j.val
 last : ∀ y z c i j,(r y z c i j).last=(d.rank y z c).last
 col : ∀ y z c i j,(r y z c i j).column=(d.rank y z c).column
omit [Fintype J] in
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

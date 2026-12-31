import Uniform2754OrdinaryHistoryProbePoolBlockPrice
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
local instance modelProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type}
structure Targets (J : Type) where
 first : List Bool → Path
 second : List Bool → List Bool → Path
 last : List Bool → List Bool → PhysicalRanks.Column → Path
 rank : List Bool → List Bool → PhysicalRanks.Column → Ranks J
 early : ∀ ys ∈ Seam.Tree.words 4,bits (first ys) 36 4=ys
 late : ∀ ys zs,zs ∈ Seam.Tree.words 4 → bits (second ys zs) 40 4=zs
 guard₁ : ∀ ys zs c,(last ys zs c).dir 44=c.1
 guard₂ : ∀ ys zs c,(last ys zs c).dir 45=c.2.1
 goal : ∀ ys zs c,(rank ys zs c).last=PhysicalRanks.word c.2.2.1
 col : ∀ ys zs c d,(rank ys zs c).column d=PhysicalRanks.word d.2.2.1
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

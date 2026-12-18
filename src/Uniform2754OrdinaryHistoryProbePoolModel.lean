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

abbrev FullDraw := BlockDraw (BlockDraw GuardDraw)
def Targets.domainLaw (d : Targets J) (U : Rim.Span) : Family FullDraw :=
  blockFamily d.first 36 U
    (fun ys V => blockFamily (d.second ys) 40 V
      (fun zs => guardFamily (d.last ys zs) (d.rank ys zs)) 56) 179

theorem Targets.exact (d : Targets J) (c h : ℕ) (size : c+h≤78) :
    RimArithmetic.transfer c h =
      (d.domainLaw (fun _ => 0)).power c h := by
  have guard (ys zs : List Bool) :=
    guardPrices (d.last ys zs) (d.rank ys zs) (d.guard₁ ys zs) (d.guard₂ ys zs)
      (d.goal ys zs) (d.col ys zs)
  have later (ys : List Bool) :=
    blockPrices (d.second ys) 40 56 _ _ (by decide) (by decide) (d.late ys) (guard ys)
  have early := blockPrices d.first 36 179 _ _ le_rfl (by decide) d.early later
  rw [RimArithmetic.transfer_normalized c h size]
  exact early (fun _ => 0) c h size

#print axioms Targets.exact
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

import Uniform2754TransportBottomDriverOuterMeterTrial
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
attribute [local irreducible] frame opening
structure Family (E : Type) (Q : ℕ) where
 x : E → Table → Network
 game : E → DigGame
 ans : E → ProbComp (Option _root_.Alias29.Digest.Answer)
 same : ∀ e, 𝒮[accDist (config (game e))] = 𝒮[ans e]
 quiet : ∀ e, (game e).oth = pure false
 trial : ∀ e r H, Trial Q (x e) (game e) r H
 trigger : ∀ e U r H L, permitted (Q-2) L → ∀ d, (trial e r H).tag U d →
  let v := x e U
  alarm (v.start (Q-2)) v.specs U Q d (v.feed (Q-2) U) (game e) r H L
namespace Family
variable {E : Type} {Q : ℕ} (a : Family E Q)
end Family
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

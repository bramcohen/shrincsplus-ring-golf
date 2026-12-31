import Uniform2754TransportBottomDriverOuterPhysicalExecution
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
namespace Services.Dispatch
attribute [local irreducible] frame opening
variable {Q : ℕ} (x : Dispatch Q) (g : DigGame) (r : Starts) (h : DigTab)
structure Retained where
 sk : SecretKey
 oracle : Table → Hash
 keep : Table → Prop
 fee : Table → Tape (Q-2) → ℚ
 nn : ∀ U d, 0 ≤ fee U d
 valid : ∀ U, x.wins sk oracle U ∧ keep U → (x.applyAt U).Valid sk oracle U
 compare : ∀ R k,
  let S : Finset Table := chunk x.status R k
  let v := x.select R k
  let c := v.observed Q g r h
  let ss := v.cells g r h
  ∀ T ∈ S, ∀ d : Tape (Q-2), ∀ W ∈ S, Coupled c ss T d W → ¬x.tag g r h T d →
    fee T d < 1 → x.wins sk oracle W ∧ keep W →
    OutsideOK c ss T d sk (oracle W) ∧ ¬ Certified c ss Q sk oracle T d W
end Services.Dispatch
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

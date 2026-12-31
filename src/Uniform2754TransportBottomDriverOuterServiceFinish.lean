import Uniform2754TransportBottomDriverOuterServiceReplay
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
variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz) (Q : ℕ)
 (sk : SecretKey) (oracle : Table → Hash)
 (U : Table) (d : Tape (Q-2)) (V : Table)
def Passed : Prop :=
 let H := oracle V
 let result := execute H c.tp (count (after c.pg sk c.adv) 0) 0
 MenuConsistent c ss H V ∧ evalWithAnswerFn H (c.pg .keygen sk) = some c.pk ∧
  3 ≤ calls H (c.pg .keygen sk) ∧ (∀ msg, 1 ≤ calls H (c.pg .sign (sk,msg))) ∧
  (result.1 = true ∧ result.2 ≤ Q)
def Delivered := snapshot c ss U d (Q-2) =
    (.done true,(Raw.eval (oracle V) c.pg sk c.tree).2.2.reverse)
def Certified :=
 Delivered c ss Q sk oracle U d V ∧
 ∀ p, let z := row c ss U d p
      ∀ y h, z.Returned Q sk oracle U y h d V ∧ z.Faithful Q sk oracle U y h d V
end Services
namespace Services
variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz) (Q : ℕ)
 (sk : SecretKey) (oracle : Table → Hash)
 (U : Table) (d : Tape (Q-2)) (V : Table)
variable (b : Table)
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

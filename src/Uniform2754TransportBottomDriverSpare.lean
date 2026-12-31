import Uniform2754TransportBottomDriverJoint
import Uniform2754TransportBottomDriverCharge
namespace Uniform2754.Compiler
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
variable {Q : ℕ}
def Spare (z : Charge Q) (extra : Table → ℚ) : Prop :=
 ∀ T out (h : Success z.m z.pos z.key z.policy T z.fuel out) draw,
   let w := physicalLayout z.m z.pos
   let a := menusAt z.m z.pos z.key z.policy T z.fuel out h
   let u := studyAt z.m z.pos z.key z.policy T z.fuel out h z.again z.fs
   let t := w.build a u
   let cfg := z.setup (evidence z.policy T) out t.excluded
   let run := (install w a u draw cfg.1).machine (compile z.pg z.adv z.tp cfg.2)
   let p := fun i : Fin (Q-2) => run.action i.val
   Retained w a u T draw →
    extra T ≤ Action.refund w t.excluded p (original t)
structure Joint (Q : ℕ) extends Charge Q where
 extra : Table → ℚ
 spare : Spare toCharge extra
namespace Joint
variable (z : Joint Q)
end Joint
end
end Uniform2754.Compiler

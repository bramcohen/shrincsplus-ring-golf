import Uniform2754TransportBottomDriverAuthentic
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
namespace Config
variable (z : Config) (Q : ℕ) (sk : SecretKey) (oracle : Table → Hash)
 (T : Table) (out : z.Outcome) (h : z.actual T z.fuel out)
 (d : Tape (Q-2)) (U : Table)
def Faithful : Prop :=
 let w := z.layout
 let a := z.menus T out h
 let u := z.study T out h
 let c := z.cfg T out h
 let t := compile z.pg z.adv z.tp c.2
 ∀ q v, Event.read q v ∈ (Raw.eval (oracle U) z.pg sk t).2.2.reverse →
   selectedRegion w q → protectedHit w a q v.toFin → Produced w a u T c.1 t d q
def Remaining (reward : Table → ℚ) (rest : Table → Tape (Q-2) → ℚ) : Prop :=
 ∀ T out (h : z.actual T z.fuel out) d U, z.Joined Q T out h d U →
   0 ≤ rest T d ∧
   (0 < reward U →
     reward U ≤ 1 ∧ z.Win Q sk oracle U (z.cfg T out h).2 ∧
     ((¬z.External Q sk oracle T out h d U ∨ z.outputs d T = 1 ∨
       (z.Returned Q sk oracle T out h d U ∧ z.Faithful Q sk oracle T out h d U)) →
       reward U ≤ rest T d))
end Config
end
end Uniform2754.Compiler.Tape

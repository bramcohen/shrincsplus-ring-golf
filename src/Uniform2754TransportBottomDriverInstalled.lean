import Uniform2754TransportBottomDriverClosure
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport (Table original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500
set_option exponentiation.threshold 10000
variable {sz : Sizes} {K A : Type} (w : Layout K) (a : K → Accepted) (u : Setup K A)
 (draw : Output K → Label → Extra) (p : Service sz (K × Coord))
 (pg : Programs sz) (sk : SecretKey) (h : Hash) (T : Table) (t : Raw sz Bool)
def Outside (s : Session sz × (K × Coord → Bool)) : Prop :=
 let x := original (w.build a u)
 match s.1.1 with
 | .done _ => True
 | .ask q _ => cached q s.1.2 = none → (∀ o, ¬Matches w a u x q o) →
     p.answer s.1.2 q (PublicRun.visible x s.2) = h q
 | .sign m _ =>
     p.sign s.1.2 m (PublicRun.visible x (((install w a u draw p).machine t).merge s)) =
      evalWithAnswerFn h (pg .sign (sk,m))
variable (tp : Coins) (adv : Adversary sz) (pk : PublicKey)
end
end Uniform2754.Compiler

import Uniform2754TransportBottomDriverConserve
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label Half)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A : Type} {n : ℕ} (w : Layout K) (a : K → Accepted) (u : Setup K A)
open OracleComp OracleSpec
open _root_.Alias29.Contest
variable (T U : Table) (draw : Layout.Output K → Label → Menu.Extra) (H : Hash)
 (p : Service sz (K × Coord)) (pg : Programs sz) (sk : SecretKey) (t : Raw sz Bool)
 (d : Tape n)
def Other (state : Session sz × (K × Coord → Bool)) : Prop :=
 let x := original (w.build a u)
 match state.1.1 with
 | .done _ => True
 | .ask q _ => cached q state.1.2 = none → ¬selectedRegion w q →
     p.answer state.1.2 q (PublicRun.visible x state.2) = H q
 | .sign m _ =>
     p.sign state.1.2 m (PublicRun.visible x (((install w a u draw p).machine t).merge state)) =
      evalWithAnswerFn H (pg .sign (sk,m))
end
end Uniform2754.Compiler.Tape

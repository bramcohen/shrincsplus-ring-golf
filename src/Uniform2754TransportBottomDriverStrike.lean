import Uniform2754TransportBottomDriverTape
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}
variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
 (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
 (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
def observation (state : Session sz × (K × Coord → Bool)) : Option Query :=
 match state.1.1 with
 | .ask q _ =>
   if cached q state.1.2 = none ∧
    g state.1.2 q (PublicRun.visible (original (w.build a u)) state.2)
   then some q else none
 | _ => none
def strike (i : Fin n) : Prop :=
 ∃ q, observation w a u g (walk w a u draw s pg g d i.val) = some q ∧
     protectedHit w a q (d i)
def survival (j : ℕ) : ℚ :=
 flag (∀ i : Fin n, i.val < j → ¬strike w a u draw s pg g d i)
end
end Uniform2754.Compiler.Tape

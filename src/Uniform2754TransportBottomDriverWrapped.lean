import Uniform2754TransportBottomDriverReplayFees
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
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
variable (c : Channel sz (K × Coord)) (δ : Dig) (r : Starts) (T : DigTab)
open Short2755.Primary.RootGame.Counter92 (Salt)
def routed (es : History sz) (q : Query) (v : View (K × Coord)) (answer : BitVec 256) :=
  resolver w a u draw v q (if h : es.length < n then
    if g es q v then BitVec.ofFin (d ⟨es.length,h⟩) else answer
    else answer)
def wrapped : Channel sz (K × Coord) where
  grant es m := closure (fun i => publicSet c.grant es i || c.grant es m i)
  payload := c.payload
  fiber es q v o := routed w a u draw g d es q v (c.fiber es q v o)
  other es q v := routed w a u draw g d es q v (c.other es q v)
theorem source_wrapped (decode : Query → Option (Salt × Message)) :
    install w a u draw (taped (c.responding decode T (opening δ r T)) g d) =
      (wrapped w a u draw g d c).responding decode T (opening δ r T) := by
  let aux (es : History sz) (q : Query) (v : View (K × Coord)) :=
    routed w a u draw g d es q v (c.selected T es q v (decode q))
  let other := wrapped w a u draw g d c
  change Service.mk other.grant (fun es m v => other.payload es m v (opening δ r T m)) aux =
    Service.mk other.grant (fun es m v => other.payload es m v (opening δ r T m))
      (fun es q v => other.selected T es q v (decode q))
  apply congrArg
  funext es q v
  unfold aux
  cases decode q <;> rfl
#print axioms source_wrapped
end
end Uniform2754.Compiler.Tape

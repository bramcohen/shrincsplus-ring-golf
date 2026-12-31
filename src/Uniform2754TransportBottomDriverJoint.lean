import Uniform2754TransportBottomDriverRent
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Action
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K : Type} [Fintype K] [DecidableEq K] (w : Layout K) (E : K × Coord → Finset Label)
 (d : K × Coord) (act : Action (K × Coord))
def live (x : K × Coord → Label) : Prop :=
 (w.firstOperand E (act.view x).1 (act.view x).2).isSome
def rent := Probe.rent (live w E act)
variable {n : ℕ} (p : Fin n → Action (K × Coord))
def bill (x : K × Coord → Label) := ∑ i, rent w E (p i) x
def refund (x : K × Coord → Label) := n * f - bill w E p x
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Action

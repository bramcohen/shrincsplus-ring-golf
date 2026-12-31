import Uniform2754TransportQueueSiteAnswers
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
open Uniform2754.Calls
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
namespace RequestView
def parse (n : ℕ) : Read Menu.Label :=
 if h : ∃ t, ∃ b : Base, ∃ v : Field → Half → Menu.Label, ∃ r : Read Half,
     n = packet b v r ∧ t = form v r then h.choose else .quarter 0 0 0
end RequestView
variable {K S : Type} (w : Layout K)
def portIndex : Port K → Option (K × Coord)
 | .q k b c d => some (k,.inl (b,c,⟨d.val+1,by omega⟩))
 | .h k b d => some (k,.inr (b,d))
 | .pair k b c => some (k,.inl (b,c,0))
 | .top .. => none
def operandIndex : Field → Option (K × Coord) :=
 Function.extend w.field portIndex (fun _ => none)
variable (E : K × Coord → Finset Menu.Label) (released : K × Coord → Bool)
def candidate (f : Field) (v : Menu.Label) : Option ((K × Coord) × Menu.Label) :=
 match w.operandIndex f with
 | none => none
 | some j => if released j = false ∧ v ∉ E j then some (j,v) else none
def classify : Read Menu.Label → Option ((K × Coord) × Menu.Label)
 | .unary p j i d x => w.candidate E released (.step p j i d) x
 | .half p i x y =>
   (w.candidate E released (.child p i false) x).or (w.candidate E released (.child p i true) y)
 | _ => none
def firstOperand (n : ℕ) := w.classify E released (RequestView.parse n)
end
end Uniform2754.Menu.Transport.QueueSite.Layout

import Uniform2754CallsMiddle
namespace Uniform2754.Calls.Wire
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 2600
variable (w : Width) (p : Place) (x : Bases) (r : Request)
def tape (h : Draw) : Tape Node Ans w := (searchReader w p x).get h
def exception (h : Draw) : Prop :=
 ¬ Goodn merkleNodeOf rsd (shape w) (tape w p x h).1 ∨ intermediate w p x h
def examined (h : Draw) : Visit w :=
 prefixVisit merkleNodeOf rsd r.good r.anyOffer (tape w p x h)
def rejected (h : Draw) : Bool :=
 (outcome merkleNodeOf rsd r.good r.anyOffer (tape w p x h)).2
structure Follows (visit : Draw → Visit w) (fail : Draw → Bool) : Prop where
 work : ∀ h, ¬ exception w p x h → (visit h).work ≤ (examined w p x r h).work
 loss : ∀ h, ¬ exception w p x h → fail h → rejected w p x r h
variable {w p x r} {visit : Draw → Visit w} {fail : Draw → Bool}
 (ok : Follows w p x r visit fail)
include ok in
include ok in
include ok in
variable (w p x r)
end
end Uniform2754.Calls.Wire

import Uniform2754ImagesStateTree
import Uniform2754ImagesStateServe
import Uniform2754ImagesSupplyRoot
namespace Uniform2754.Calls.Wire.Opening
open _root_.Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node rsd)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
set_option exponentiation.threshold 600
variable (w : Width) (p : Place) (x : Bases) (r : Request)
def rootMachine (a : Table) :=
  weave (treeMachine w p x a (levels w) 0) (treeMachine w p x a (levels w) 1)
def runMachine (p : Place) (r : Request) (a : Table) (cap : ℕ) (m : Machine Node) :=
  (serving (eqr (rsd 7)) m.next r.good r.anyOffer (readUpper p a .offer)
    722181 14 (startCursor cap) m.start).map (fun y => (y.1,y.2.1))
def streamed (a : Table) :=
  runMachine p r a (capAt w (levels w)) (rootMachine w p x a)

theorem runMachine_ok (a : Table) (cap : ℕ) (m : Machine Node) (g : ℕ → Option Node)
    (b : ∃ P : Provides m.next g, P.atIndex m.start 0)
    (v : ℕ × Bool) (d : Cursor Node) (e : online p r a cap g = some (v,d)) :
    runMachine p r a cap m = some (v,d) := by
  obtain ⟨P,h⟩ := b
  obtain ⟨z,u,_⟩ := serving_ok (eqr (rsd 7)) m.next r.good r.anyOffer
    (readUpper p a .offer) g P 722181 14 (startCursor cap) m.start v d h e
  rw [runMachine,u]
  rfl

theorem streamedGood (h : Draw) (e : ¬exception w p x h) :
    let a := packets h
    let l := directList w p x a (levels w) 0
    let u := directList w p x a (levels w) 1
    let v := physicalOutcome w p x r a
    ∃ m, streamed w p x r a = some (v,m) ∧ m.position = drawsNeeded 7 v.1 l u := by
  obtain ⟨b,c⟩ := bothReady w p x h e
  have s := woven (treeMachine_ok w p x _ _ _ b) (treeMachine_ok w p x _ _ _ c)
  obtain ⟨d,g,q⟩ := online_ok w p x r h e
  exact ⟨d,runMachine_ok p r _ _ _ _ s _ _ g,q⟩
#print axioms streamedGood
end
end Uniform2754.Calls.Wire.Opening

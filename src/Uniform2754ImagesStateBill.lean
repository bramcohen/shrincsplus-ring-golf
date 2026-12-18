import Uniform2754ImagesStateRootPrice
import Uniform2754ImagesStatePolicy
import Uniform2754ImagesTotalDemand
namespace Uniform2754.Calls.Wire.Opening
open _root_.Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node rsd)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
set_option exponentiation.threshold 600
variable (w : Width) (p : Place) (x : Bases) (r : Request)
def bill (a : Table) :=
  let t := rootMachine w p x a
  (serving (eqr (rsd 7)) t.next r.good r.anyOffer (readUpper p a .offer)
    722181 14 (startCursor (capAt w (levels w))) t.start).map fun y =>
    (y.1,y.2.1.position + treeSpend w p x a (levels w) 0 y.2.2.2.1 +
      treeSpend w p x a (levels w) 1 y.2.2.2.2)

theorem billGood (h : Draw) (e : ¬exception w p x h) :
    let a := packets h
    let v := physicalOutcome w p x r a
    bill w p x r a = some (v,rootDemand w p x a v.1) := by
  obtain ⟨b,c⟩ := bothReady w p x h e
  obtain ⟨d,g,q⟩ := online_ok w p x r h e
  obtain ⟨z,t,k⟩ := rootMeter p r (packets h) (capAt w (levels w))
    (treePaid w p x _ _ _ b) (treePaid w p x _ _ _ c)
    (readyLength w p x b) (readyLength w p x c) _ d g
  dsimp only [bill,rootMachine]
  rw [t]
  have eq := k.trans (show _ = rootDemand w p x (packets h) (physicalOutcome w p x r (packets h)).1 by rw [q]; rfl)
  exact congrArg (fun n => some (physicalOutcome w p x r (packets h),n)) eq
#print axioms billGood
end
end Uniform2754.Calls.Wire.Opening

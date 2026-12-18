import Uniform2754ImagesStateZero
import Uniform2754ImagesStateIndexed
import Uniform2754ImagesLeafCache
namespace Uniform2754.Calls.Wire.Opening
open _root_.Uniform2754.Calls.Stream
open Alias29.Shortage (Node merkleNodeOf)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
variable (h : Table) (w : Width) (p : Position)
def halfMachine (i : Fin 128) (x : Base) : Machine Label :=
  mapFeed (fun _ _ => true) (fun y => rebuild h (half p i y.1 y.2)) 5
    (weave (tabulate (buildQuarter h p i x false)) (tabulate (buildQuarter h p i x true)))

theorem halfMachine_ok (i : Fin 128) (x : Base) :
    realizes (halfMachine h p i x) ((List.finRange (HSize w)).map
      (fun k => rebuild h (hSite h w p i x k))) := by
  have le : HSize w ≤ queue.length := by rw [queue_length];cases w <;> decide
  exact zeroPairs _ _ (buildQuarter h p i x false) (buildQuarter h p i x true)
    (fun y => rebuild h (half p i y.1 y.2)) (tickets w) le (fun _ => rfl)
    (tabulated _) (tabulated _)

def ownerMachine (o : Fin 64) (x : Base × Base) : Machine Node :=
  mapFeed (fun _ _ => true) (fun y => merkleNodeOf (finish h p o y.1 y.2)) (HSize w)
    (weave (halfMachine h p (sub o 0) x.1) (halfMachine h p (sub o 1) x.2))

theorem ownerMachine_ok (o : Fin 64) (x : Base × Base) :
    realizes (ownerMachine h w p o x) (labels (actualRoot h w p o x)) := by
  have eq := zeroPairs _ _ _ _ (fun y : Label × Label => merkleNodeOf (finish h p o y.1 y.2))
    (rootTickets w) (rootLength w) (fun _ => rfl)
    (halfMachine_ok h w p (sub o 0) x.1) (halfMachine_ok h w p (sub o 1) x.2)
  simpa only [ownerMachine,labels,Function.comp_def,actualRoot,sideSite,pick,index,Bool.false_eq_true,if_false,if_true] using eq
#print axioms halfMachine_ok
#print axioms ownerMachine_ok
end
end Uniform2754.Calls.Wire.Opening

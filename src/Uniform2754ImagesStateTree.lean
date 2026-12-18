import Uniform2754ImagesStateOwner
import Uniform2754ImagesFeedReady
namespace Uniform2754.Calls.Wire.Opening
open _root_.Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500
set_option exponentiation.threshold 600
variable (w : Width) (p : Place) (x : Bases) (h : Table)
def treeMachine : RowsSpec → ℕ → Machine Node
  | [],j =>
    let o := Fin.ofNat 64 j
    ownerMachine h w (widen p) o (x o)
  | (b,_)::xs,j =>
    let c := Channel.merge (Fin.ofNat 5 xs.length) (Fin.ofNat 32 j)
    mapFeed (eqr (rsd b)) (fun y => merkleNodeOf (readUpper p h c y)) (capAt w xs)
      (weave (treeMachine xs (2*j)) (treeMachine xs (2*j+1)))

theorem treeMachine_ok (xs : RowsSpec) (j : ℕ) (e : feedReady w p x h xs j) :
    realizes (treeMachine w p x h xs j) (directList w p x h xs j) := by
  induction xs generalizing j with
  | nil => exact ownerMachine_ok h w (widen p) _ _
  | cons z xs ih =>
    obtain ⟨b,n⟩ := z
    rw [feedReady] at e
    obtain ⟨_,l,u⟩ := e
    have hl := readyLength w p x l
    have hu := readyLength w p x u
    rw [treeMachine,directList,combine,hl,hu]
    exact pairMachine _ _ _ _ _ _ _ _ hl hu (ih _ l) (ih _ u)
#print axioms treeMachine_ok
end
end Uniform2754.Calls.Wire.Opening

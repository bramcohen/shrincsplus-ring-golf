import Uniform2754ImagesStreamTree
import Uniform2754ImagesStreamWalk
import Uniform2754ImagesTotalDemand
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 6000
variable (w : Width) (p : Place) (x : Bases) (r : Request) (a : Table)

def RootReplay (bill : ℕ) (answer : ℕ × Bool) : Prop :=
  ∃ k c d l u offers,
    Replay w p x a (levels w) 0 ((k+1)/2) l c ∧
    Replay w p x a (levels w) 1 (k/2) u d ∧
    joinRead 7 722181 answer.1 l u k = (k,offers) ∧
    Calls.walk r.good r.anyOffer (readUpper p a .offer) offers 14 = answer ∧
    bill = k+c+d+answer.1

theorem replayRoot : RootReplay w p x r a (used w p x r a) (physicalOutcome w p x r a) := by
  let n := (physicalOutcome w p x r a).1
  let l := directList w p x a (levels w) 0
  let u := directList w p x a (levels w) 1
  let k := drawsNeeded 7 n l u
  exact ⟨k,_,_,_,_,_,replayTree w p x a _ 0 ((k+1)/2),replayTree w p x a _ 1 (k/2),
    joinStep 7 722181 n l u,Stream.walkPrefix r.good r.anyOffer (readUpper p a .offer)
      (directOffers w p x a) 14,rfl⟩
#print axioms replayRoot
end
end Uniform2754.Calls.Wire.Opening

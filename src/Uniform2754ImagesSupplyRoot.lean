import Uniform2754ImagesMeter
import Uniform2754ImagesSupplySize
import Uniform2754ImagesSupplyMerge
import Uniform2754ImagesSupplyWalk
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node rsd)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 7500
def online (p : Place) (r : Request) (a : Table) (cap : ℕ) (get : ℕ → Option Node) :=
  Stream.serve (eqr (rsd 7)) get r.good r.anyOffer (readUpper p a .offer)
    722181 14 (Stream.startCursor cap)
variable (w : Width) (p : Place) (x : Bases) (r : Request) (h : Draw)
theorem online_ok (e : ¬exception w p x h) :
    let a := packets h
    let l := directList w p x a (levels w) 0
    let u := directList w p x a (levels w) 1
    let v := physicalOutcome w p x r a
    ∃ m, online p r a (capAt w (levels w)) (Stream.pull l u) = some (v,m) ∧
      m.position = drawsNeeded 7 v.1 l u := by
  let a := packets h
  let l := directList w p x a (levels w) 0
  let u := directList w p x a (levels w) 1
  let cap := capAt w (levels w)
  let offers := directOffers w p x a
  let v := physicalOutcome w p x r a
  obtain ⟨bl,bu⟩ := bothReady w p x h e
  have atMost := suppliedAt 7 cap l u (readyLength w p x bl) (readyLength w p x bu) 722181
  have size : offers.length = 722181 := countOffers w p x h e
  have ok : Stream.supplies (eqr (rsd 7)) (Stream.pull l u) (Stream.startCursor cap) offers := by
    intro i hi
    obtain ⟨c,g,_⟩ := atMost i (hi.trans size.le)
    exact ⟨c,g⟩
  obtain ⟨m,d,b⟩ := Stream.serveWalk _ _ r.good r.anyOffer (readUpper p a .offer) offers 14 _ ok
  rw [size] at d
  have le : v.1 ≤ 722181 := countFits w p x r a
  obtain ⟨c,g,z⟩ := atMost v.1 le
  have same : m = c := congrArg Prod.snd (Option.some.inj (b.symm.trans g))
  exact ⟨m,d,same.symm ▸ z⟩
#print axioms online_ok
end
end Uniform2754.Calls.Wire.Opening

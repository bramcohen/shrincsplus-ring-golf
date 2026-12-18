import Uniform2754ImagesFeed
import Uniform2754ImagesCharges
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 5500

def feedMerge (b n t cap : ℕ) (get : ℕ → Option Node) :=
  (Stream.feed (eqr (rsd b)) get (cap+cap) 0 t ⟨[],[]⟩).map fun z => (z.1,z.2.take n)

theorem feedMerge_ok (b n t cap : ℕ) (l u : List Node) (hl : l.length = cap) (hu : u.length = cap) :
    feedMerge b n t cap (Stream.pull l u) = some (drawsNeeded b t l u,(combine b n l u).take t) := by
  have e := Stream.feed_ok (eqr (rsd b)) l u (hl.trans hu.symm) (l.length+u.length) 0 t
      (by omega)
  rw [Stream.exactRead] at e
  have a : Stream.loaded l u 0 = ⟨[],[]⟩ := by simp [Stream.loaded]
  rw [a] at e
  rw [feedMerge,show cap+cap = l.length+u.length by omega,e]
  simp only [Option.map_some,drawsNeeded,scan_eq,combine,List.take_take,min_comm]
#print axioms feedMerge_ok
end
end Uniform2754.Calls.Wire.Opening

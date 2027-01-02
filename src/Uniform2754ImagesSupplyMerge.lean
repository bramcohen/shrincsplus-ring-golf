import Uniform2754ImagesSupply
import Uniform2754ImagesFeed
import Uniform2754ImagesCharges
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node rsd)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 5800

theorem suppliedAt (b cap : ℕ) (l u : List Node) (hl : l.length = cap)
    (hu : u.length = cap) (n t : ℕ) (e : t ≤ n) :
    ∃ c, Stream.resumeCursor (eqr (rsd b)) (Stream.pull l u) (Stream.startCursor cap) t =
        some ((combine b n l u).take t,c) ∧ c.position = drawsNeeded b t l u := by
  let r := eqr (rsd b)
  let get := Stream.pull l u
  have z := Stream.observeBatches r get [t] cap
  rw [Stream.allBatches,List.sum_singleton] at z
  have f := Stream.feed_ok r l u (hl.trans hu.symm) (cap+cap) 0 t (by omega)
  rw [show Stream.loaded l u 0 = ⟨[],[]⟩ by simp [Stream.loaded]] at f
  unfold get at z
  rw [f,show cap+cap = l.length+u.length by omega,Stream.exactRead] at z
  cases a : Stream.resumeCursor r (Stream.pull l u) (Stream.startCursor cap) t with
  | none => rw [a] at z;contradiction
  | some v =>
    rw [a,Option.map_some] at z
    have d := Option.some.inj z
    refine ⟨v.2,?_,?_⟩
    · rw [combine,List.take_take,min_eq_left e]
      exact congrArg some (Prod.ext (congrArg Prod.snd d) rfl)
    · rw [drawsNeeded,scan_eq]
      exact congrArg Prod.fst d
#print axioms suppliedAt
end
end Uniform2754.Calls.Wire.Opening

import Uniform2754ImagesStreamStop
import Uniform2754ImagesDemand
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 5500
section
theorem beforeIndex {n m : ℕ} {i : Fin n} (h : i ∈ (List.finRange n).take m) : i.val < m := by
  obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_take] at e
  split at e
  · obtain ⟨b,c⟩ := List.getElem?_eq_some_iff.mp e
    rw [← c,List.getElem_finRange]
    assumption
  · contradiction

theorem beforeDraw (n t : ℕ) (k : Fin n × Fin n)
    (e : k ∈ (disc (fun _ _ => true) (List.finRange n) (List.finRange n) (n+n)).take t) :
    k.1.val < (extensions n t+1)/2 ∧ k.2.val < extensions n t/2 := by
  let z := List.finRange n
  let f : Fin n → Fin n → Bool := fun _ _ => true
  have a (m : ℕ) : (Stream.readPairs f z z m 0 t).2 = (disc f z z m).take t := by
    simpa [disc] using Stream.readList f z z m 0 t
  have cut : (disc f z z (extensions n t)).take t = (disc f z z (n+n)).take t := by
    rw [←a,←a]
    exact congrArg Prod.snd (Stream.trim f z z (n+n) t)
  change k ∈ (disc f z z (n+n)).take t at e
  rw [← cut] at e
  obtain ⟨_,l,r⟩ := mem_disc f z z (extensions n t) k (List.mem_of_mem_take e)
  exact ⟨beforeIndex l,beforeIndex r⟩
#print axioms beforeDraw
end

theorem getBefore {V : Type} (xs : List V) (i : Fin xs.length) (t : ℕ) (e : i.val < t) :
    xs.get i ∈ xs.take t := by
  refine List.mem_iff_getElem?.mpr ⟨i.val,?_⟩
  rw [List.getElem?_take,if_pos e,List.getElem?_eq_getElem i.isLt]
  rfl

theorem quarterBefore (w : Width) (t : ℕ) (k : Fin (HSize w)) (e : k.val < t) :
    (tickets w k).1.val < (extensions 5 t+1)/2 ∧ (tickets w k).2.val < extensions 5 t/2 := by
  apply beforeDraw 5 t
  exact getBefore queue (k.castLE (by rw [queue_length];cases w <;> decide)) t e

theorem sideBefore (w : Width) (t : ℕ) (k : Fin (rootCount w)) (e : k.val < t) :
    (rootTickets w k).1.val < (extensions (HSize w) t+1)/2 ∧
    (rootTickets w k).2.val < extensions (HSize w) t/2 := by
  apply beforeDraw (HSize w) t
  have h := getBefore (rootQueue w) (k.castLE (rootLength w)) t e
  change rootTickets w k ∈ (rootQueue w).take t at h
  rw [rootQueue,two_mul] at h
  exact h
#print axioms sideBefore
#print axioms quarterBefore
end
end Uniform2754.Calls.Wire.Opening

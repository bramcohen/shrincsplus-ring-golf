import Uniform2754ImagesStreamStop
import Uniform2754ImagesDemand
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 5500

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
end Uniform2754.Calls.Wire.Opening

import Uniform2754ImagesLeafBounds
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4500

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

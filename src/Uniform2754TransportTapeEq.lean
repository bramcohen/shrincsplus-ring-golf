import Uniform2754TransportLoss
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
variable (k l : Read Half → ℕ) (v u : Read Half → Option Label) (rs log : Tape)

theorem playback_sub :
    (run playback k v rs.length rs log).2 ⊆ log ++ rs := by
  induction rs generalizing log with
  | nil => simp [run]
  | cons i rs ih =>
    simp only [List.length_cons,run,playback,List.head?_cons,List.tail_cons]
    apply List.Subset.trans (ih _)
    split
    · intro a ha
      exact List.mem_append.mpr ((List.mem_append.mp ha).imp_right (List.mem_cons_of_mem _))
    · simp

theorem playback_same
    (eq : ∀ i ∈ log ++ rs, ∀ j ∈ log ++ rs, k i = k j ↔ l i = l j) :
    (run playback k v rs.length rs log).2 = (run playback l u rs.length rs log).2 := by
  induction rs generalizing log with
  | nil => rfl
  | cons i rs ih =>
    have e : (lookup k i log).isSome = (lookup l i log).isSome := by
      apply Bool.eq_iff_iff.mpr
      rw [lookup_mem,lookup_mem,List.mem_map,List.mem_map]
      exact exists_congr fun j => and_congr_right fun hj =>
        eq j (List.mem_append_left _ hj) i (by simp)
    simp only [List.length_cons,run,playback,List.head?_cons,List.tail_cons,e]
    apply ih
    have sub : (if (lookup l i log).isSome then log else log ++ [i]) ++ rs ⊆ log ++ i :: rs := by
      split
      · intro a ha
        exact List.mem_append.mpr ((List.mem_append.mp ha).imp_right (List.mem_cons_of_mem _))
      · simp
    exact fun a ha b hb => eq a (sub ha) b (sub hb)

#print axioms playback_same
end
end Uniform2754.Menu.Transport.QueueSite.Layout

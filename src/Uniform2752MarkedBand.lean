import Uniform2752MarkedTickets

/-!
# A single exceptional event for a band of first dates

Each draw has at most one first date. Split the unrestricted sum
into the sum under the permanent limits T and one probability for
the entire band outside T. This is the event priced by marked_ticket_spill
for the middle range in LargePhysical2752 §4.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

theorem band_split {q : ℕ} (J : Finset ℕ) (E : ℕ → Bucket q → Ticket → Prop)
    (T : Bucket q → Ticket → Prop)
    (unique : ∀ a r i j, E i a r → E j a r → i = j) :
    ∑ j ∈ J, prob q (E j) =
      (∑ j ∈ J, prob q (fun a r => E j a r ∧ T a r)) +
      prob q (fun a r => ¬ T a r ∧ ∃ j ∈ J, E j a r) := by
  rw [← prob_sum, ← prob_sum q J (fun j a r => E j a r ∧ T a r)]
  unfold prob
  rw [← avgPlus]
  refine congrArg avg (funext fun a => ?_)
  rw [← avgPlus]
  refine congrArg avg (funext fun r => ?_)
  by_cases ht : T a r
  · simp [Masks.ind, ht]
  by_cases he : ∃ j ∈ J, E j a r
  · have one : ∑ j ∈ J, Masks.ind (E j a r) = 1 := by
      obtain ⟨i, hi, ei⟩ := he
      rw [sum_eq_single_of_mem i hi]
      · exact if_pos ei
      · intro j _ ne
        exact if_neg (fun ej => ne (unique a r j i ej ei))
    rw [one]
    simp [Masks.ind, ht, he]
  · have zero : ∑ j ∈ J, Masks.ind (E j a r) = 0 :=
      sum_eq_zero fun j hj => if_neg fun e => he ⟨j,hj,e⟩
    rw [zero]
    simp [Masks.ind, ht, he]

theorem deep_band_split (k : Fin 3) (q : ℕ) (J : Finset ℕ) (T : Bucket q → Ticket → Prop) :
    ∑ j ∈ J, prob q (deepAt j k q) =
      (∑ j ∈ J, prob q (fun a r => deepAt j k q a r ∧ T a r)) +
      prob q (fun a r => ¬ T a r ∧ ∃ j ∈ J, deepAt j k q a r) :=
  band_split J (fun j => deepAt j k q) T (fun _ _ _ _ f g => firstUnique _ _ f.2 g.2)

end
end Short2755.Primary.RootGame.Alias29.Reentry

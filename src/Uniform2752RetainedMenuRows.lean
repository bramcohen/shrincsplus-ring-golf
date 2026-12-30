import Uniform2752RetainedMenuChecks

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

open Finset FirstCover

theorem side_valid (e j : ℕ) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (fourth 1 29)) (hj : j < 36)
    (hb : supported 1 j b) : sideCheck e j b = true := by
  have buckets : sideBucket e = true := by
    have h : e ∈ ({1,2,3,4,5,8,13,20,33} : Finset ℕ) :=
      (show MiddleBand.endpoints false (fourth 1 29) = ({1,2,3,4,5,8,13,20,33} : Finset ℕ)
        by decide +kernel) ▸ he
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact sideBucket1
    · exact sideBucket2
    · exact sideBucket3
    · exact sideBucket4
    · exact sideBucket5
    · exact sideBucket8
    · exact sideBucket13
    · exact sideBucket20
    · exact sideBucket33
  have pair := List.all_eq_true.mp buckets j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at pair
  cases b
  · exact pair.1
  have lo : 7 - (1 : Fin 3).val ≤ j+2 := hb rfl
  exact pair.2.resolve_left (by omega)

theorem side_spec {e j : ℕ} {b : Bool} (h : sideCheck e j b = true) :
    (price e j b).price j = 2^88 ∧
    (∀ s, s < j → preCheck e j b s = true) ∧
    (∀ s, 36 ≤ s → s < 44 → lateCheck e j b s = true) := by
  simp only [sideCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  refine ⟨h.1.1,h.1.2,fun s lo hi => ?_⟩
  simpa only [show 36 + (s-36) = s by omega] using h.2 (s-36) (by omega)

#print axioms side_valid
#print axioms side_spec
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded

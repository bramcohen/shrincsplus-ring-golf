import Uniform2752InteriorScaled

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

theorem paid_of_members (k : Fin 3) (q : ℕ) (S : Source k q)
    (g : ℕ × ℕ) (cost : ℕ)
    (bill :
      (∑ c ∈ (cases selected k q).filter (fun c => bandKey k q c = g),
        ∑ x ∈ S.family.toPaths.members selected c,
          avg (fun a => avg (S.family.toPaths.mass x a))) ≤
        handoff * ((cost : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200))) :
    (∑ c ∈ (cases selected k q).filter (fun c => bandKey k q c = g),
      avg (fun a => avg (S.family.toPaths.sched selected c a))) ≤
      handoff * ((cost : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200)) := by
  refine le_trans ?_ bill
  exact le_of_eq (sum_congr rfl fun c _ => S.family.toPaths.average selected c)

#print axioms paid_of_members
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

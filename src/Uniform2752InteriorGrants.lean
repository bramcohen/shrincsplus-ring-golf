import Uniform2752InteriorQuotas
import Uniform2752InteriorShares

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

theorem grant_tickets (a : Fin 3 → ℕ → ℕ × ℕ → ℕ)
    (data : ∀ (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val+1),
      ∃ rate : ℕ,
        let q := i.val+1
        let S := fromTickets k q lo i.isLt (menuAt q rate)
        let C := cases selected k q
        let key := bandKey k q
        ∀ g ∈ C.image key,
          (∑ c ∈ C.filter (fun c => key c = g),
            ∑ x ∈ S.family.toPaths.members selected c,
              avg (fun a => avg (S.family.toPaths.mass x a))) ≤
            handoff * ((grant (C.image key) (quota k q) (a k q) g : ℚ) / denom k q)) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  apply quota_tickets
  intro k i lo
  obtain ⟨rate,bill⟩ := data k i lo
  let q := i.val+1
  let groups := (cases selected k q).image (bandKey k q)
  exact ⟨rate,grant groups (quota k q) (a k q),bill,
    Or.inr (grant_sum groups (quota k q) (a k q))⟩

#print axioms grant_tickets
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

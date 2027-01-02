import Uniform2752LargeFirstReadRows

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000


variable {q : ℕ} (k : Fin 3) (r : Ticket) (v : Fin q → Donor.Tape45 (Event.width k))

theorem initial_site (l : Fin q) : ((paths45 k v l).site 0).val = (v l).1.val := rfl

theorem initial_set (S : Finset (Fin q)) (same : ∀ l, (v l).1 = Event.owner k r ↔ l ∈ S) :
    actualSet k r v 0 = S := by
  ext l
  rw [← same,actualSet,mem_filter,and_iff_right (mem_univ _)]
  change (paths45 k v l).site 0 = (Event.path k r).site 0 ↔ _
  rw [Fin.ext_iff,initial_site,Fin.ext_iff]
  rfl

theorem far_time (l : Fin q) (s : ℕ)
    (far : Donor.distant (Event.path k r) s ((paths45 k v l).site s).val) : 0 < s := by
  by_contra! le
  have eq : s = 0 := by omega
  subst s
  obtain ⟨z,lo,hi,hit⟩ := far
  rw [initial_site] at hit
  have width := (Event.limits k).2
  have target : ((Event.path k r).site 0).val = (Event.owner k r).val := rfl
  omega

theorem extra_far (s : ℕ) : Donor.distant (Event.path k r) s (Rank.arrivalSite (Event.path k r) s) := by
  refine ⟨1024+((Event.path k r).dir s).toNat,?_,?_,?_⟩
  · omega
  · cases (Event.path k r).dir s <;> decide
  simp [Rank.arrivalSite,Nat.add_assoc]

#print axioms initial_set
#print axioms far_time
#print axioms extra_far
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff

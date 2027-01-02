import Uniform2752LargeFirstReadGuard
import Uniform2752LargeFirstReadFootprint

/-! The terminal guard can share a date with the ordinary footprint
without sharing a site. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Refresh
open Finset Contacts Donor Contacts.Sieve
open Uniform2752InteriorBandTariff
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem pick_guard {w : Path} {s j : ℕ} {T : Terms} {m : Pick} (live : s < 44)
    (hm : m ∈ menu w j s T) {v : ℕ × ℕ} (hv : v ∈ pickSites w s m)
    (date : v.1 = 44) {g : ℕ} (off : guardOffset g) :
    v.2 ≠ ((w.site v.1).val + g) % 2049 := by
  rw [menu] at hm
  rcases mem_insert.mp hm with rfl|hm
  · rw [pickSites,mem_singleton] at hv
    subst v
    exact (live.ne date).elim
  rcases mem_insert.mp hm with rfl|hm
  · rw [pickSites,mem_singleton] at hv
    subst v
    exact Rank.guard_O_apart w s g off
  split at hm
  · simp at hm
  split at hm
  · obtain ⟨A,ha,rfl⟩ := mem_image.mp hm
    rw [pickSites] at hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    have hpool : k ∈ retainedPool s := mem_powerset.mp (mem_filter.mp ha).1 hk
    obtain ⟨bound,safe⟩ := (mem_filter.mp hpool).2
    refine Rank.guard_X_apart w s k.1.val k.2.val (by omega) bound ?_ g off
    change s+2+k.1.val = 44 at date
    unfold Later.Grid.removed at safe
    intro e
    omega
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hm
  rw [pickSites] at hv
  obtain ⟨⟨i,x⟩,hk,rfl⟩ := mem_image.mp hv
  change s+2+i = 44 at date
  exact Rank.guard_X_apart w s i x (by omega) (complete_inside ha hk).2.1
    (fun _ => by omega) g off

theorem footprint_guard {w : Path} {S : Finset ℕ} {j : ℕ} {T : ℕ → Terms}
    {m : S → Pick} (live : ∀ s ∈ S, s < 44) (mem : m ∈ plans w S j T)
    {v : ℕ × ℕ} (hv : v ∈ footprint w S m)
    (date : v.1 = 44) {g : ℕ} (off : guardOffset g) :
    v.2 ≠ ((w.site v.1).val + g) % 2049 := by
  obtain ⟨s,_,h⟩ := mem_biUnion.mp hv
  exact pick_guard (live s.val s.property) (Fintype.mem_piFinset.mp mem s) h date off

#print axioms footprint_guard
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Refresh

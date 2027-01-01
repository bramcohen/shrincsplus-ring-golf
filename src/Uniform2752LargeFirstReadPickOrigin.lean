import Uniform2752LargeFirstReadSeparate

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Refresh
open Finset Contacts Donor Contacts.Sieve
open Uniform2752InteriorBandTariff
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def rooted (w : Path) (s : ℕ) (v : ℕ × ℕ) :=
  (∃ a ≤ 9, s+a = v.1 ∧ placed w s a v.2) ∧
    ∀ a, s+1+a = v.1 → ¬ placed w (s+1) a v.2

theorem rooted_tip (w : Path) (s i x : ℕ) (age : i ≤ 7) (bound : x ≤ 2^i) :
    rooted w s (tipKey w s (i,x)) := by
  refine ⟨⟨i+2,by omega,by change s+(i+2) = s+2+i; omega,placed_marker w s i x bound⟩,?_⟩
  intro a ha
  change s+1+a = s+2+i at ha
  rw [show a = i+1 by omega]
  exact marker_excludes w s i x age bound

theorem pick_rooted {w : Path} {s j : ℕ} {T : Terms} {m : Pick}
    (hm : m ∈ menu w j s T) {v : ℕ × ℕ} (hv : v ∈ pickSites w s m) :
    rooted w s v := by
  rw [menu] at hm
  rcases mem_insert.mp hm with rfl|hm
  · rw [pickSites,mem_singleton] at hv
    subst v
    refine ⟨⟨0,by decide,rfl,placed_D w s⟩,?_⟩
    intro a e
    change s+1+a = s at e
    omega
  rcases mem_insert.mp hm with rfl|hm
  · rw [pickSites,mem_singleton] at hv
    subst v
    refine ⟨⟨1,by decide,rfl,placed_O w s⟩,?_⟩
    intro a e
    change s+1+a = s+1 at e
    rw [show a = 0 by omega]
    exact outer_excludes w s
  split at hm
  · simp at hm
  split at hm
  · obtain ⟨A,ha,rfl⟩ := mem_image.mp hm
    rw [pickSites] at hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    have hpool : k ∈ retainedPool s := mem_powerset.mp (mem_filter.mp ha).1 hk
    exact rooted_tip w s k.1.val k.2.val (by omega) (mem_filter.mp hpool).2.1
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hm
  rw [pickSites] at hv
  obtain ⟨⟨i,x⟩,hk,rfl⟩ := mem_image.mp hv
  obtain ⟨date,bound,_⟩ := complete_inside ha hk
  exact rooted_tip w s i x (by omega) bound

theorem pick_disjoint {w : Path} {s t j : ℕ} {T U : Terms} {m n : Pick} (lt : s < t)
    (hm : m ∈ menu w j s T) (hn : n ∈ menu w j t U) :
    Disjoint (pickSites w s m) (pickSites w t n) := by
  refine disjoint_left.mpr fun v hv hv' => ?_
  obtain ⟨a,_,date,pl⟩ := (pick_rooted hn hv').1
  exact (pick_rooted hm hv).2 (t-(s+1)+a) (by omega)
    (placed_shift w t a v.2 pl (s+1) lt)

#print axioms pick_disjoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Refresh

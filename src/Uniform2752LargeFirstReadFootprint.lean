import Uniform2752LargeFirstReadApart
import Uniform2752LargeFirstHorizon

/-! For every selected ordinary menu, the union of its sites
is distant from the target and disjoint from the arrival parent. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Refresh
open Finset Contacts Donor Contacts.Sieve
open Uniform2752InteriorBandTariff
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def apart (w : Path) (v : ℕ × ℕ) :=
  distant w v.1 v.2 ∧ v.2 ≠ Rank.arrivalSite w v.1 ∧
    ∃ a g, placed w a g v.2 ∧ a+g = v.1 ∧ g ≤ 9

theorem apart_tip (w : Path) (s i x : ℕ) (age : i ≤ 7) (bound : x ≤ 2^i) :
    apart w (tipKey w s (i,x)) := by
  refine ⟨?_,Rank.apart_X w s i x age bound,
    s,i+2,placed_marker w s i x bound,by change s+(i+2) = s+2+i; omega,by omega⟩
  change distant w (s+2+i) (markerSite w s i x)
  rw [show s+2+i = s+(i+2) by omega]
  exact placed_distant w s _ _ (placed_marker w s i x bound) (by omega)

theorem pick_apart {w : Path} {s j : ℕ} {T : Terms} {m : Pick}
    (hm : m ∈ menu w j s T) {v : ℕ × ℕ} (hv : v ∈ pickSites w s m) :
    apart w v := by
  rw [menu] at hm
  rcases mem_insert.mp hm with rfl|hm
  · rw [pickSites,mem_singleton] at hv
    subst v
    exact ⟨placed_distant w s 0 _ (placed_D w s) (by decide),Rank.apart_D w s,
      s,0,placed_D w s,rfl,by decide⟩
  rcases mem_insert.mp hm with rfl|hm
  · rw [pickSites,mem_singleton] at hv
    subst v
    exact ⟨placed_distant w s 1 _ (placed_O w s) (by decide),Rank.apart_O w s,
      s,1,placed_O w s,rfl,by decide⟩
  split at hm
  · simp at hm
  split at hm
  · obtain ⟨A,ha,rfl⟩ := mem_image.mp hm
    rw [pickSites] at hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    have hpool : k ∈ retainedPool s := mem_powerset.mp (mem_filter.mp ha).1 hk
    exact apart_tip w s k.1.val k.2.val (by omega) (mem_filter.mp hpool).2.1
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hm
  rw [pickSites] at hv
  obtain ⟨⟨i,x⟩,hk,rfl⟩ := mem_image.mp hv
  obtain ⟨date,bound,_⟩ := complete_inside ha hk
  exact apart_tip w s i x (by dsimp at date; omega) bound

theorem footprint_apart {w : Path} {S : Finset ℕ} {j : ℕ} {T : ℕ → Terms}
    {m : S → Pick} (mem : m ∈ plans w S j T)
    {v : ℕ × ℕ} (hv : v ∈ footprint w S m) : apart w v := by
  obtain ⟨s,_,h⟩ := mem_biUnion.mp hv
  exact pick_apart (Fintype.mem_piFinset.mp mem s) h

#print axioms footprint_apart
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Refresh

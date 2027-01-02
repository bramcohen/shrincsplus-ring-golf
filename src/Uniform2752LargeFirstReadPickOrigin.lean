import Uniform2752LargeFirstReadFootprint

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Refresh
open Finset Contacts Donor Contacts.Sieve
open Uniform2752InteriorBandTariff
open scoped Classical
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1200000

theorem outer_excludes (w : Path) (s : ℕ) : ¬ placed w (s+1) 0 (siteO w s) := by
  rintro ⟨x,hx,eq⟩
  rw [siteO,Nat.mod_mod,w.follows] at eq
  simp only [step,pow_zero,mul_one] at eq
  cases bit : w.dir s <;>
    simp only [bit,Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false] at eq <;> omega

theorem marker_excludes (w : Path) (s i x : ℕ) (age : i ≤ 7) (bound : x ≤ 2^i) :
    ¬ placed w (s+1) (i+1) (markerSite w s i x) := by
  rintro ⟨y,hy,eq⟩
  have pos : 0 < 2^i := by positivity
  have size : 2^i ≤ 128 := Nat.pow_le_pow_right (by decide) age
  have right : (w.site (s+1)).val * 2^(i+1) % 2049 =
      (4*(w.site s).val * 2^i + (w.dir s).toNat * (2^i*2)) % 2049 := by
    rw [w.follows]
    change ((2*(w.site s).val + (w.dir s).toNat)%2049 * 2^(i+1))%2049 = _
    rw [Nat.mod_mul_mod,pow_succ]
    congr 1
    ring
  have left : markerSite w s i x =
      (4*(w.site s).val * 2^i + (if w.dir s = false then 3 else 0)*2^i + 1024 + x)%2049 := by
    rw [markerSite,outerChild,Nat.add_assoc _ 1024 x,Nat.add_mod,Nat.mod_mul_mod,
      ← Nat.add_mod,add_mul]
    simp only [Nat.add_assoc]
  rw [left,Nat.mod_mod,Nat.add_assoc _ 1024 y,Nat.add_mod _ (1024+y),right,← Nat.add_mod] at eq
  simp only [Nat.add_assoc] at eq
  rw [pow_succ] at hy
  cases bit : w.dir s <;>
    simp only [bit,Bool.toNat_true,Bool.toNat_false,Bool.true_eq_false,if_false,if_true,
      zero_mul,one_mul] at eq <;>
    have := Rank.cancel_origin eq (by omega) (by omega) <;> omega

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

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Refresh

import Uniform2752LargeFirstReadFootprint

/-! Any later root, translated to the frame immediately after s,
lies in the half selected by the target. The outer choice and the
marker quarter of s are both outside that half. -/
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

#print axioms outer_excludes
#print axioms marker_excludes
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Refresh

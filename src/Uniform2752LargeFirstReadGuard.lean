import Uniform2752LargeFirstReadApart
import Uniform2752LargeSweepTips

/-! Guard offsets cannot coincide with ordinary sites at 44.
The age-seven exclusions remove both outer extremes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
open Contacts Donor
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem guard_O_apart (w : Path) (s g : ℕ) (off : guardOffset g) :
    siteO w s ≠ ((w.site (s+1)).val + g) % 2049 := by
  unfold siteO
  rw [w.follows]
  simp only [step,Nat.mod_add_mod]
  unfold guardOffset at off
  cases w.dir s <;>
    simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false] <;> omega

theorem guard_X_apart (w : Path) (s i x : ℕ) (age : i ≤ 7) (bound : x ≤ 2^i)
    (ends : i = 7 → 0 < x ∧ x < 128)
    (g : ℕ) (off : guardOffset g) :
    markerSite w s i x ≠ ((w.site (s+2+i)).val + g) % 2049 := by
  obtain ⟨base,e,he,eq,me⟩ := tip_coordinates w s i x
  have pos : 0 < 2^i := by positivity
  have size : 2^i ≤ 128 := Nat.pow_le_pow_right (by decide) age
  have tip : x < 128 ∧ (2^i = 128 → 0 < x) := by
    by_cases h : i = 7
    · exact ⟨(ends h).2,fun _ => (ends h).1⟩
    have small : 2^i ≤ 64 := Nat.pow_le_pow_right (by decide) (by omega : i ≤ 6)
    omega
  rw [me,eq,Nat.mod_add_mod]
  simp only [Nat.add_assoc]
  clear me eq
  unfold guardOffset at off
  cases w.dir s <;>
    simp only [Bool.toNat_true,Bool.toNat_false,Bool.true_eq_false,
      if_false,if_true,zero_mul,one_mul] <;>
    intro hit <;> have := cancel_origin hit (by omega) (by omega) <;> omega

#print axioms guard_O_apart
#print axioms guard_X_apart
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank

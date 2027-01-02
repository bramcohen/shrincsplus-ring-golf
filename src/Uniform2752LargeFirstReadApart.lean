import Uniform2752LargeFirstReadBand

/-! At a given date the arrival parent cannot be an ordinary
footprint site. For an outer tip the two suffixes lie in disjoint
parts of the four quarters starting at its root. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
open Contacts Donor
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem apart_D (w : Path) (s : ℕ) : siteD w s ≠ arrivalSite w s := by
  unfold siteD arrivalSite
  cases w.dir s <;> simp <;> omega

theorem apart_O (w : Path) (s : ℕ) : siteO w s ≠ arrivalSite w (s+1) := by
  unfold siteO arrivalSite
  rw [w.follows]
  simp only [step]
  cases w.dir s <;> cases w.dir (s+1) <;>
    simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false] <;> omega

theorem tip_coordinates (w : Path) (s i x : ℕ) :
    ∃ base e, e < 2^i*2 ∧
      (w.site (s+2+i)).val = (base + (w.dir s).toNat * (2^i*2) + e) % 2049 ∧
      markerSite w s i x =
        (base + (if w.dir s = false then 3 else 0) * 2^i + 1024 + x) % 2049 := by
  let e := encode (i+1) (read w (s+1) (i+1))
  have he : e < 2^i*2 := by rw [← pow_succ]; exact small _ _
  let base := 4*(w.site s).val * 2^i
  have eq : (w.site (s+2+i)).val =
      (base + (w.dir s).toNat * (2^i*2) + e) % 2049 := by
    rw [show s+2+i = s+1+(i+1) by omega,position,w.follows]
    change (((2*(w.site s).val+(w.dir s).toNat)%2049)*2^(i+1)+e)%2049 = _
    rw [Nat.add_mod,Nat.mod_mul_mod,← Nat.add_mod,pow_succ,add_mul]
    unfold base
    congr 3
    ring
  have me : markerSite w s i x =
      (base + (if w.dir s = false then 3 else 0) * 2^i + 1024 + x) % 2049 := by
    unfold markerSite outerChild
    rw [Nat.add_assoc,Nat.add_mod,Nat.mod_mul_mod,← Nat.add_mod,add_mul]
    simp only [base,Nat.add_assoc]
  exact ⟨base,e,he,eq,me⟩

theorem cancel_origin {a x y : ℕ} (eq : (a+x)%2049 = (a+y)%2049)
    (hx : x < 2049) (hy : y < 2049) : x = y := by
  have h := Nat.ModEq.add_left_cancel' a eq
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h

theorem apart_X (w : Path) (s i x : ℕ) (age : i ≤ 7) (bound : x ≤ 2^i) :
    markerSite w s i x ≠ arrivalSite w (s+2+i) := by
  obtain ⟨base,e,he,eq,me⟩ := tip_coordinates w s i x
  have pos : 0 < 2^i := by positivity
  have size : 2^i ≤ 128 := Nat.pow_le_pow_right (by decide) age
  rw [me,arrivalSite,eq,Nat.add_assoc _ 1024 (w.dir _).toNat,Nat.mod_add_mod]
  simp only [Nat.add_assoc]
  have small : (w.dir (s+(2+i))).toNat ≤ 1 := by cases w.dir (s+(2+i)) <;> decide
  clear me eq
  cases w.dir s <;>
    simp only [Bool.toNat_true,Bool.toNat_false,Bool.true_eq_false,
      if_false,if_true,zero_mul,one_mul] <;>
    intro hit <;> have := cancel_origin hit (by omega) (by omega) <;> omega

#print axioms apart_D
#print axioms apart_O
#print axioms apart_X
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank

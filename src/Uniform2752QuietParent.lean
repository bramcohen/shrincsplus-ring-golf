import Uniform2752QuietExcl
namespace Short2755.Primary.RootGame.Alias29.Reentry
set_option autoImplicit false
set_option maxHeartbeats 400000
theorem two_mul_mod_iff (d m : ℕ) (hd : d < 2049) :
  (2 * d) % 2049 = m % 2049 ↔ d = (1025 * m) % 2049 := by
 have inv : (1025 * (2 * d)) % 2049 = d := by
  have e : 1025 * (2 * d) = d + 2049 * d := by omega
  rw [e, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hd
 constructor
 · intro h
   calc d = (1025 * (2 * d)) % 2049 := inv.symm
    _ = (1025 * ((2 * d) % 2049)) % 2049 := (Nat.mul_mod_mod _ _ _).symm
    _ = (1025 * (m % 2049)) % 2049 := by rw [h]
    _ = (1025 * m) % 2049 := Nat.mul_mod_mod _ _ _
 · intro h
   subst h
   have e : 2 * (1025 * m) = m + 2049 * m := by omega
   calc (2 * ((1025 * m) % 2049)) % 2049 = (2 * (1025 * m)) % 2049 := Nat.mul_mod_mod _ _ _
    _ = m % 2049 := by rw [e, Nat.add_mul_mod_self_left]
theorem nd_iff (d r : ℕ) (hd : d < 2049) (hr : r < 2049) (b c : Bool) :
  (2 * d + b.toNat + 2049 - c.toNat) % 2049 = r ↔
   d = (1025 * (r + c.toNat + 2048 * b.toNat)) % 2049 := by
 rw [← two_mul_mod_iff d _ hd]
 cases b <;> cases c <;>
  simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
#print axioms two_mul_mod_iff
#print axioms nd_iff
end Short2755.Primary.RootGame.Alias29.Reentry

import Alias29Layout
namespace Alias29.Digest
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
theorem limbV (a : Answer) : (limbs a).2.1.val = a.val / 2^78 % 2^50 := by
 change a.val / 2^64 / 2^14 % 2^50 = _
 rw [Nat.div_div_eq_div_mul];rfl
theorem limbW (a : Answer) : (limbs a).2.2.1.val = a.val / 2^130 % 2^62 := by
 change a.val / 2^64 / 2^14 / 2^50 / 4 % 2^62 = _
 rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul];rfl
theorem limbZ (a : Answer) : (limbs a).2.2.2.val = a.val / 2^193 := by
 change a.val / 2^64 / 2^14 / 2^50 / 4 / 2^62 / 2 = _
 rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,
     Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul];rfl
theorem rawBits_low (a : Answer) : (limbs a).1.val%2^64 = a.val%2^64 := by
 let b := chunks a
 let h := b.2.1.val + 2^14 * (b.2.2.2.1.val + 4*b.2.2.2.2.2.1.val)
 change (a.val%2^64 + 2^64*h)%2^64 = _
 rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
theorem slice (r a b m : Nat) (h : a*b ∣ m) : r%m/a%b = r/a%b := by
 rw [←Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h, Nat.mod_mul_right_div_self]
set_option maxHeartbeats 16000
set_option maxRecDepth 512
end Alias29.Digest

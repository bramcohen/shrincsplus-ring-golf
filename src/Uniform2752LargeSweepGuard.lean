import Uniform2752LargeSweepExit

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

theorem guard_apart {a b z : ℕ} (low : 512 ≤ z) (high : z ≤ 1537)
    (lo : b < a+512) (hi : a < b+512) :
    ¬ a ≡ b+z [MOD 2049] := by
  intro e
  have lower : a < b+z := by omega
  have upper : b+z-a < 2049 := by omega
  have h : 0 ≡ b+z-a [MOD 2049] := by
    apply Nat.ModEq.add_left_cancel' a
    rw [Nat.add_zero,Nat.add_sub_of_le lower.le]
    exact e
  change 0%2049 = (b+z-a)%2049 at h
  rw [Nat.mod_eq_of_lt upper] at h
  omega

/-- Adding k to the source handles both ordinary and shifted markers.
The target suffix t need not use the same bits as the contact. -/
theorem guard_miss {base src dst k x t z m : ℕ}
    (hs : (src+k) % 2049 = (base + 1024 + x) % 2049)
    (hd : dst % 2049 = (base * 2^(m+1) + t + z) % 2049)
    (low : 512 ≤ z) (high : z ≤ 1537)
    (lo : k * 2^(m+1) + 2^m + t < 512)
    (hi : x * 2^(m+1) + 2^(m+1) ≤ k * 2^(m+1) + 2^m + 512) :
    ¬ (fiber src (m+1) dst).Nonempty := by
  rintro ⟨b,hb⟩
  have bsmall := small (m+1) b
  have edge := (mem_filter.mp hb).2
  unfold endpoint at edge
  have shift : ((base+1024+x)*2^(m+1) + encode (m+1) b + 2^m) =
      base * 2^(m+1) + (x * 2^(m+1) + encode (m+1) b) + 2049 * 2^m := by
    rw [pow_succ]
    ring
  have same : (base * 2^(m+1) + (x * 2^(m+1) + encode (m+1) b)) % 2049 =
      (base * 2^(m+1) + (k*2^(m+1)+2^m+t+z)) % 2049 := by
    have eq : ((base+1024+x)*2^(m+1) + encode (m+1) b) % 2049 =
        ((src+k)*2^(m+1) + encode (m+1) b) % 2049 := by
      rw [Nat.add_mod,Nat.mul_mod,← hs,← Nat.mul_mod,← Nat.add_mod]
    rw [← Nat.add_mul_mod_self_left _ 2049 (2^m),← shift,
      Nat.add_mod,eq,← Nat.add_mod,add_mul,add_right_comm (src*_)]
    have alt := congrArg (fun v => v % 2049) edge
    simp only [Nat.mod_mod,hd] at alt
    rw [add_assoc (src*_+_),Nat.add_mod,alt,← Nat.add_mod]
    congr 1
    ring
  exact guard_apart low high (by omega : k*2^(m+1)+2^m+t < x*2^(m+1)+encode (m+1) b+512)
    (by omega) (Nat.ModEq.add_left_cancel' (base * 2^(m+1)) same)
theorem guard_D {base src dst x t z m : ℕ}
    (hs : src % 2049 = (base + 1024 + x) % 2049) (hx : x ≤ 1)
    (hd : dst % 2049 = (base * 2^(m+1) + t + z) % 2049)
    (low : 512 ≤ z) (high : z ≤ 1537) (ht : t < 2^(m+1)) (short : m+1 ≤ 8) :
    ¬ (fiber src (m+1) dst).Nonempty := by
  have power : 2^m ≤ 128 := Nat.pow_le_pow_right (by decide) (show m ≤ 7 by omega)
  have span := Nat.mul_le_mul_right (2^(m+1)) hx
  apply guard_miss (k := 0) hs hd low high <;>
    simp only [zero_mul,one_mul,pow_succ] at ht span ⊢ <;> omega

theorem guard_O {base src dst x t z m : ℕ}
    (hs : (src+1) % 2049 = (base + 1024 + x) % 2049) (hx : x ≤ 3)
    (hd : dst % 2049 = (base * 2^(m+1) + t + z) % 2049)
    (low : 512 ≤ z) (high : z ≤ 1537) (ht : t < 2^(m+1)) (short : m+1 ≤ 7) :
    ¬ (fiber src (m+1) dst).Nonempty := by
  have power : 2^m ≤ 64 := Nat.pow_le_pow_right (by decide) (show m ≤ 6 by omega)
  have span := Nat.mul_le_mul_right (2^(m+1)) hx
  apply guard_miss hs hd low high <;>
    simp only [one_mul,pow_succ] at ht span ⊢ <;> omega

theorem guard_X {base src dst x t z m n : ℕ}
    (hs : src % 2049 = (base + 1024 + x) % 2049) (hx : x ≤ 2^(n-(m+1)))
    (hd : dst % 2049 = (base * 2^(m+1) + t + z) % 2049)
    (low : 512 ≤ z) (high : z ≤ 1537) (ht : t < 2^n) (lag : m+1 ≤ n) (short : n ≤ 8) :
    ¬ (fiber src (m+1) dst).Nonempty := by
  have power : 2^m ≤ 128 := Nat.pow_le_pow_right (by decide) (show m ≤ 7 by omega)
  have total : 2^n ≤ 256 := Nat.pow_le_pow_right (by decide) short
  have span := Nat.mul_le_mul_right (2^(m+1)) hx
  rw [← pow_add,Nat.sub_add_cancel lag] at span
  apply guard_miss (k := 0) hs hd low high <;>
    simp only [zero_mul,pow_succ] at span ⊢ <;> omega
theorem guard_exit {base src dst x t z n : ℕ}
    (hs : (src+1) % 2049 = (base + x) % 2049) (hx : x ≤ 2)
    (hd : dst % 2049 = (base * 2^n + t + z) % 2049)
    (low : 512 ≤ z) (high : z ≤ 1537) (ht : t < 2^n) (short : n ≤ 8) :
    ¬ (fiber src n dst).Nonempty := by
  rintro ⟨b,hb⟩
  have bsmall := small n b
  have span := Nat.mul_le_mul_right (2^n) hx
  have power : 2^n ≤ 256 := Nat.pow_le_pow_right (by decide) short
  have edge := (mem_filter.mp hb).2
  unfold endpoint at edge
  have same : (base * 2^n + (x * 2^n + encode n b)) % 2049 =
      (base * 2^n + (2^n+t+z)) % 2049 := by
    rw [← add_assoc,← add_mul,Nat.add_mod,Nat.mul_mod,← hs,
      ← Nat.mul_mod,← Nat.add_mod,add_mul,one_mul,add_right_comm (src*_)]
    have alt := congrArg (fun v => v % 2049) edge
    simp only [Nat.mod_mod,hd] at alt
    rw [Nat.add_mod,alt,← Nat.add_mod]
    congr 1
    ring
  exact guard_apart low high (by omega : 2^n+t < x*2^n+encode n b+512)
    (by omega) (Nat.ModEq.add_left_cancel' (base * 2^n) same)

#print axioms guard_exit
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor

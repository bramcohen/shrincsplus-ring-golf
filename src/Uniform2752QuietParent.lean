import Uniform2752QuietExcl

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): twenty-fourth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
"`U_c` sends each copy at `d` to `2d - c` and `2d + 1 - c`": the two parents of a residue).
Statement first. `two_mul_mod_iff`: for `d < 2049`, `(2 * d) % 2049 = m % 2049 ↔ d = (1025 * m) % 2049`.
`nd_iff`: for `d, r < 2049` and bits `b, c`, the new signed difference `(2 * d + b + 2049 - c) % 2049` equals `r`
iff `d = (1025 * (r + c + 2048 * b)) % 2049`, which are exactly the two parents used by `U c`
(`b = 0`: `(1025 * (r + c)) % 2049`, `b = 1`: `(1025 * (r + c + 2048)) % 2049`).
The hypotheses are jointly satisfiable (any `d, r < 2049`, any `m`, any bits). -/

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

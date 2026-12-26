import Uniform2752QuietDP

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): thirty-first step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
"the unreduced location of a prefix" `n = s * 2^t + (first t bits)`; appending a bit sends `n` to `2 * n + b`).
Statement first. `tl z0 c t` is the unreduced target location after `t` steps from `z0` with bits `c`:
`tl z0 c 0 = z0`, `tl z0 c (t+1) = 2 * tl z0 c t + (c t).toNat`. `dif n m = (n % 2049 + 2049 - m % 2049) % 2049` is the
signed difference of two unreduced locations. `dif_lt`: `dif n m < 2049`.
`dif_core`: for `p, q < 2049`, `β, γ ≤ 1`: `((2*p+β)%2049 + 2049 - (2*q+γ)%2049) % 2049 = (2 * ((p + 2049 - q) % 2049) + β + 2049 - γ) % 2049`.
`dif_step`: `dif (2 * n + b.toNat) (2 * m + c.toNat) = ndf (dif n m) b c`.
`sum_two_mul_range`: `∑ i ∈ range (2 * K), f i = ∑ n ∈ range K, (f (2 * n) + f (2 * n + 1))`.
The hypotheses are jointly satisfiable (any naturals and bits). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Unreduced target location after `t` steps. -/
def tl (z0 : ℕ) (c : ℕ → Bool) : ℕ → ℕ
  | 0 => z0
  | t + 1 => 2 * tl z0 c t + (c t).toNat

/-- Signed difference of two unreduced locations. -/
def dif (n m : ℕ) : ℕ := (n % 2049 + 2049 - m % 2049) % 2049

theorem dif_lt (n m : ℕ) : dif n m < 2049 := Nat.mod_lt _ (by decide)

theorem dif_core (p q β γ : ℕ) (hp : p < 2049) (hq : q < 2049) (hβ : β ≤ 1) (hγ : γ ≤ 1) :
    ((2 * p + β) % 2049 + 2049 - (2 * q + γ) % 2049) % 2049 =
      (2 * ((p + 2049 - q) % 2049) + β + 2049 - γ) % 2049 := by
  have m1 : (2 * p + β) % 2049 = if 2 * p + β < 2049 then 2 * p + β else 2 * p + β - 2049 := by
    split_ifs <;> omega
  have m2 : (2 * q + γ) % 2049 = if 2 * q + γ < 2049 then 2 * q + γ else 2 * q + γ - 2049 := by
    split_ifs <;> omega
  have m3 : (p + 2049 - q) % 2049 = if q ≤ p then p - q else p + 2049 - q := by
    split_ifs <;> omega
  rw [m1, m2, m3]
  split_ifs <;> omega

theorem dif_step (n m : ℕ) (b c : Bool) :
    dif (2 * n + b.toNat) (2 * m + c.toNat) = ndf (dif n m) b c := by
  have hp := Nat.mod_lt n (by decide : 2049 > 0)
  have hq := Nat.mod_lt m (by decide : 2049 > 0)
  have e1 : (2 * n + b.toNat) % 2049 = (2 * (n % 2049) + b.toNat) % 2049 := by omega
  have e2 : (2 * m + c.toNat) % 2049 = (2 * (m % 2049) + c.toNat) % 2049 := by omega
  unfold dif ndf
  rw [e1, e2]
  exact dif_core (n % 2049) (m % 2049) b.toNat c.toNat hp hq (toNat_le b) (toNat_le c)

theorem sum_two_mul_range (f : ℕ → ℕ) (K : ℕ) :
    ∑ i ∈ range (2 * K), f i = ∑ n ∈ range K, (f (2 * n) + f (2 * n + 1)) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    show ∑ i ∈ range (2 * K + 1 + 1), f i = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    exact Nat.add_assoc _ _ _

#print axioms dif_step
#print axioms sum_two_mul_range
end Short2755.Primary.RootGame.Alias29.Reentry

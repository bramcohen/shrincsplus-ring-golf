/-! UNTESTED. The exact integer ceiling criterion for a threshold formula `(x + d - 1) / d`: for `d > 0`,
`(x+d-1)/d <= n` iff `x <= n*d` (public form of the private lemma in `LightTerminalSeven`), plus the converse bound
`x <= (x+d-1)/d * d`. No `sorry`. -/
namespace Uniform2754.LightCeil

theorem ceil_le_iff (x d n : Nat) (hd : 0 < d) : (x+d-1)/d ≤ n ↔ x ≤ n*d := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  omega

theorem le_ceil_mul (x d : Nat) (hd : 0 < d) : x ≤ (x+d-1)/d * d :=
  (ceil_le_iff x d _ hd).mp (Nat.le_refl _)

#print axioms ceil_le_iff
#print axioms le_ceil_mul
end Uniform2754.LightCeil

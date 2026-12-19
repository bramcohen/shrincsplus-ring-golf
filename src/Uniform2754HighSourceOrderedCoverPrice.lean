import Uniform2754HighSourceOrderedCoverSplit
/-!
The Catalan price of a root (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`Fc s n` : the price of a root `n` dates before the leaves (date 46): `Fc s 0 = s 46`, `Fc s (n+1) = (s (45 - n) + Fc s n)^2`.  `Fp s t = Fc s (46 - t)`.
`Fp_succ` : `Fp s t = (s t + Fp s (t+1))^2` for `t <= 45`.
`bsum_Fp` : `bsum s (Fp s (t + k)) k t = Fp s t` for `t + k <= 46` (the block generating function at `z = F_T` is the price of the root: the open count marginalises out).
`Fp_nonneg` : `0 <= s` on `[0, 46]` gives `0 <= Fp s t`.
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts
noncomputable section

def Fc (s : ℕ → ℚ) : ℕ → ℚ
  | 0 => s 46
  | n + 1 => (s (45 - n) + Fc s n) ^ 2

def Fp (s : ℕ → ℚ) (t : ℕ) : ℚ := Fc s (46 - t)

theorem Fp_succ (s : ℕ → ℚ) (t : ℕ) (ht : t ≤ 45) : Fp s t = (s t + Fp s (t + 1)) ^ 2 := by
  unfold Fp
  obtain ⟨n, hn⟩ : ∃ n, 46 - t = n + 1 := ⟨45 - t, by omega⟩
  have h2 : 46 - (t + 1) = n := by omega
  have h3 : 45 - n = t := by omega
  rw [hn, h2, Fc, h3]

theorem bsum_Fp (s : ℕ → ℚ) : ∀ (k t : ℕ), t + k ≤ 46 → bsum s (Fp s (t + k)) k t = Fp s t := by
  intro k
  induction k with
  | zero => intro t _; simp [bsum]
  | succ k ih =>
    intro t ht
    have h1 := ih (t + 1) (by omega)
    rw [show t + 1 + k = t + (k + 1) by omega] at h1
    show (s t + bsum s (Fp s (t + (k + 1))) k (t + 1)) ^ 2 = Fp s t
    rw [h1, Fp_succ s t (by omega)]

theorem Fp_nonneg (s : ℕ → ℚ) (hs : ∀ t, t ≤ 46 → 0 ≤ s t) : ∀ t, t ≤ 46 → 0 ≤ Fp s t := by
  intro t ht
  unfold Fp
  have : ∀ n, n ≤ 46 → 0 ≤ Fc s n := by
    intro n
    induction n with
    | zero => intro _; exact hs 46 le_rfl
    | succ n ih =>
      intro hn
      unfold Fc
      exact sq_nonneg _
  exact this _ (by omega)

#print axioms bsum_Fp
end
end Short2755.Primary.RootGame.Alias29.Contacts

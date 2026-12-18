import Uniform2754ChainLateProofProfile
/-! CH34 (amine-s1): a fast integer form of `Profile.coeff`.

`Profile.coeff p i d` is a doubly recursive definition; the table checks of `ProfileFits` need
it at `i = n ≤ 77` and all `d ≤ n`.  With `C i d = 2048^d * coeff p i d` the recurrence is an
integer one, `C (i+1) (d+1) = C i (d+1) + (d+1) * r_i * C i d` with `r_i ∈ {8, 4, 2, 1}`, which
`crow` evaluates row by row.  `crow_spec` shows the two agree. -/
namespace Uniform2754.ProfileFit
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full

/-- `2048 * Profile.rate`, a natural number. -/
def rateN (p : Profile) (i : ℕ) : ℕ :=
  if i < p.high then 8 else if i < p.high + p.mid then 4 else if i < p.recent then 2 else 1

theorem rate_eq (p : Profile) (i : ℕ) : p.rate i = (rateN p i : ℚ) := by
  unfold Profile.rate rateN
  split_ifs <;> norm_num

/-- One step of the row recurrence: `new d = old d + d * r * old (d - 1)`. -/
def stepAux (r : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | d, prev, x :: xs => (x + d * r * prev) :: stepAux r (d + 1) x xs

def step (r : ℕ) (row : List ℕ) : List ℕ := stepAux r 0 0 row

/-- The integer rows `C i d = 2048^d * coeff p i d`, `d ≤ n`. -/
def crow (p : Profile) (n : ℕ) : ℕ → List ℕ
  | 0 => 1 :: List.replicate n 0
  | i + 1 => step (rateN p i) (crow p n i)

theorem stepAux_length (r d prev : ℕ) (xs : List ℕ) : (stepAux r d prev xs).length = xs.length := by
  induction xs generalizing d prev with
  | nil => rfl
  | cons x xs ih => simp [stepAux, ih]

theorem crow_length (p : Profile) (n i : ℕ) : (crow p n i).length = n + 1 := by
  induction i with
  | zero => simp [crow]
  | succ i ih => simp [crow, step, stepAux_length, ih]

theorem stepAux_getD (r : ℕ) (xs : List ℕ) : ∀ (d prev j : ℕ),
    (stepAux r d prev xs).getD j 0 =
      if j < xs.length then xs.getD j 0 + (d + j) * r * (if j = 0 then prev else xs.getD (j - 1) 0)
      else 0 := by
  induction xs with
  | nil => intro d prev j; simp [stepAux]
  | cons x xs ih =>
    intro d prev j
    cases j with
    | zero => simp [stepAux]
    | succ j =>
      simp only [stepAux, List.getD_cons_succ, ih, List.length_cons]
      by_cases h : j < xs.length
      · have h' : j + 1 < xs.length + 1 := by omega
        simp only [h, h', if_true, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        cases j with
        | zero => simp
        | succ j => simp; left; left; omega
      · have h' : ¬ j + 1 < xs.length + 1 := by omega
        simp [h, h']

theorem coeff_zero_right (p : Profile) (i : ℕ) : p.coeff i 0 = 1 := by
  cases i <;> simp [Profile.coeff]

theorem crow_spec (p : Profile) (n : ℕ) : ∀ (i d : ℕ), d ≤ n →
    (((crow p n i).getD d 0 : ℕ) : ℚ) = p.coeff i d * 2048 ^ d := by
  intro i
  induction i with
  | zero =>
    intro d hd
    cases d with
    | zero => simp [crow, Profile.coeff]
    | succ d =>
      simp [crow, Profile.coeff, List.getD_eq_getElem?_getD, List.getElem?_replicate] <;>
        split <;> rfl
  | succ i ih =>
    intro d hd
    have hlen : d < (crow p n i).length := by rw [crow_length]; omega
    simp only [crow, step, stepAux_getD, hlen, if_true]
    cases d with
    | zero =>
      have h0 := ih 0 (Nat.zero_le _)
      rw [coeff_zero_right] at h0
      simp only [zero_mul, if_true, add_zero] at h0 ⊢
      rw [coeff_zero_right]
      simpa using h0
    | succ d =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, zero_add, Profile.coeff]
      push_cast
      rw [ih (d + 1) hd, ih d (by omega), rate_eq]
      push_cast
      ring

#print axioms crow_spec
end Uniform2754.ProfileFit

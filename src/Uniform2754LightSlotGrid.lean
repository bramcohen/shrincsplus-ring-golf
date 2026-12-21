import Uniform2754ChainRadiusProofJointShiftArrPoly

/-! UNTESTED. The q16 arrival layout uses nine rows of nine digits.
A late arrival shifts by nine, an early arrival by ten. The unused
triangle stays zero, so shifts never wrap into the next row. -/
namespace Uniform2754.LightSlotGrid
open Polynomial
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate
open Alias29.Radix
set_option maxHeartbeats 1800000

def step (B A E L : ℕ) : ℕ := (A + L*A*B^9 + E*A*B^10) % B^81

noncomputable def nextPoly (P : Polynomial ℕ) (E L : ℕ) :=
  P + C L * (P * Polynomial.X^9) + C E * (P * Polynomial.X^10)

def Matches (P : Polynomial ℕ) (p : ℕ → ℕ → ℕ) : Prop :=
  ∀ n < 9, ∀ e < 9, P.coeff (9*n+e) = if e ≤ n then p n e else 0

def nextTable (p : ℕ → ℕ → ℕ) (E L n e : ℕ) :=
  p n e + E * (if 0 < e then p (n-1) (e-1) else 0) +
    L * (if e < n then p (n-1) e else 0)

theorem matches_step {P : Polynomial ℕ} {p : ℕ → ℕ → ℕ}
    (h : Matches P p) (E L : ℕ) :
    Matches (nextPoly P E L) (nextTable p E L) := by
  intro n hn e he
  rw [nextPoly, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul,
    coeff_mul_X_pow', coeff_mul_X_pow', h n hn e he]
  have late : (if 9 ≤ 9*n+e then P.coeff (9*n+e-9) else 0) =
      (if e < n then p (n-1) e else 0) := by
    by_cases a : 9 ≤ 9*n+e
    · rw [if_pos a, show 9*n+e-9 = 9*(n-1)+e by omega, h (n-1) (by omega) e he]
      split_ifs <;> first | rfl | omega
    · rw [if_neg a, if_neg (by omega)]
  have early : (if 10 ≤ 9*n+e then P.coeff (9*n+e-10) else 0) =
      (if 0 < e ∧ e ≤ n then p (n-1) (e-1) else 0) := by
    by_cases a : 10 ≤ 9*n+e
    · rw [if_pos a]
      by_cases z : e = 0
      · rw [show 9*n+e-10 = 9*(n-2)+8 by omega, h (n-2) (by omega) 8 (by decide),
          if_neg (by omega), if_neg (by omega)]
      · rw [show 9*n+e-10 = 9*(n-1)+(e-1) by omega, h (n-1) (by omega) (e-1) (by omega)]
        split_ifs <;> first | rfl | omega
    · rw [if_neg a, if_neg (by omega)]
  rw [late, early, nextTable]
  by_cases a : e ≤ n
  · simp only [a, and_true, if_true]
    exact add_right_comm _ _ _
  · simp only [if_neg a, if_neg (by omega : ¬ e < n), if_neg (by omega : ¬ (0 < e ∧ e ≤ n)),
      mul_zero, add_zero]

theorem eval_next (P : Polynomial ℕ) (B E L : ℕ) :
    (nextPoly P E L).eval B = P.eval B + L*P.eval B*B^9 + E*P.eval B*B^10 := by
  simp only [nextPoly, eval_add, eval_mul, eval_C, eval_pow, eval_X, mul_assoc]

theorem step_mod (P : Polynomial ℕ) (B E L : ℕ) :
    step B (P.eval B % B^81) E L = (nextPoly P E L).eval B % B^81 := by
  rw [step, eval_next]
  have h := Nat.mod_modEq (P.eval B) (B^81)
  exact (h.add ((h.mul_left L).mul_right (B^9))).add ((h.mul_left E).mul_right (B^10))

theorem read_grid (P : Polynomial ℕ) (B i : ℕ) (hi : i < 81) (big : P.eval 1 < B) :
    unpack B (P.eval B % B^81) i = P.coeff i := by
  have digit (z j : ℕ) : unpack B z j = z / B^j % B := by
    induction j generalizing z with
    | zero => simp [unpack]
    | succ j ih => rw [unpack, ih, Nat.div_div_eq_div_mul, pow_succ']
  rw [← readEval P B i big, digit, digit, ← Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (show B^i*B ∣ B^81 by
      rw [← pow_succ]
      exact Nat.pow_dvd_pow B hi), Nat.mod_mul_right_div_self]

abbrev Rates := List (ℕ × ℕ)

def packed (B : ℕ) : Rates → ℕ
  | [] => 1
  | (E,L) :: xs => step B (packed B xs) E L

def table : Rates → ℕ → ℕ → ℕ
  | [] => fun n e => if n = 0 ∧ e = 0 then 1 else 0
  | (E,L) :: xs => nextTable (table xs) E L

def mass : Rates → ℕ
  | [] => 1
  | (E,L) :: xs => mass xs + L * mass xs + E * mass xs

private noncomputable def gridPoly : Rates → Polynomial ℕ
  | [] => 1
  | (E,L) :: xs => nextPoly (gridPoly xs) E L

private theorem grid_matches (xs : Rates) : Matches (gridPoly xs) (table xs) := by
  induction xs with
  | nil =>
    intro n hn e he
    simp only [gridPoly, table, coeff_one]
    split_ifs <;> first | rfl | omega
  | cons x xs ih =>
    obtain ⟨E,L⟩ := x
    exact matches_step ih E L

private theorem mass_eq (xs : Rates) : (gridPoly xs).eval 1 = mass xs := by
  induction xs with
  | nil => simp [gridPoly, mass]
  | cons x xs ih =>
    obtain ⟨E,L⟩ := x
    simp only [gridPoly, eval_next, one_pow, mul_one, ih, mass]

private theorem packed_eq (B : ℕ) (h : 1 < B) (xs : Rates) :
    packed B xs = (gridPoly xs).eval B % B^81 := by
  induction xs with
  | nil =>
    simp only [packed, gridPoly, eval_one]
    exact (Nat.mod_eq_of_lt (one_lt_pow₀ h (by decide : (81:ℕ) ≠ 0))).symm
  | cons x xs ih =>
    obtain ⟨E,L⟩ := x
    rw [packed, ih, gridPoly, step_mod]

theorem packed_digit (B : ℕ) (h : 1 < B) (xs : Rates) (big : mass xs < B)
    (n e : ℕ) (hn : n < 9) (he : e < 9) :
    unpack B (packed B xs) (9*n+e) = if e ≤ n then table xs n e else 0 := by
  rw [packed_eq B h, read_grid (gridPoly xs) B (9*n+e) (by omega) (by rwa [mass_eq])]
  exact grid_matches xs n hn e he

#print axioms packed_digit

#print axioms matches_step
#print axioms step_mod
#print axioms read_grid
end Uniform2754.LightSlotGrid

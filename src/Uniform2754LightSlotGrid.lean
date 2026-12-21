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

/-- Shift-and-mask implementation for a binary field of any width. -/
theorem step_bits (width A E L : ℕ) :
    (A + ((A*L) <<< (9*width)) + ((A*E) <<< (10*width))) &&&
      ((1 <<< (81*width)) - 1) = step (2^width) A E L := by
  simp only [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, step,
    ← pow_mul]
  rw [Nat.mul_comm width 9, Nat.mul_comm width 10, Nat.mul_comm width 81,
    Nat.mul_comm L A, Nat.mul_comm E A]

def lanes (xs : Rates) (i : ℕ) :=
  if i < 81 ∧ i%9 ≤ i/9 then table xs (i/9) (i%9) else 0

theorem lanes_zero (xs : Rates) (i : ℕ) (hi : 81 ≤ i) : lanes xs i = 0 := by
  exact if_neg (by omega)

private theorem encode_small (B d x : ℕ) (hx : x < B^d) :
    encode B d (unpack B x) = x := by
  induction d generalizing x with
  | zero =>
    rw [pow_zero] at hx
    simp [encode, show x = 0 by omega]
  | succ d ih =>
    have pos : 0 < B := by
      by_contra! h
      simp [show B = 0 by omega] at hx
    have hdiv : x / B < B^d := by
      rw [Nat.div_lt_iff_lt_mul pos]
      simpa only [pow_succ, Nat.mul_comm] using hx
    have splitDigit :
        encode B (d+1) (unpack B x) = x%B + B * encode B d (unpack B (x/B)) := by
      unfold encode
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      simp only [unpack, pow_zero, mul_one]
      refine congrArg (x%B + ·) (Finset.sum_congr rfl fun i _ => ?_)
      rw [pow_succ', mul_left_comm]
    rw [splitDigit, ih (x/B) hdiv, Nat.mod_add_div]

theorem packed_encode (B : ℕ) (h : 1 < B) (xs : Rates) (big : mass xs < B) :
    packed B xs = encode B 81 (lanes xs) := by
  have small : packed B xs < B^81 := by
    rw [packed_eq B h]
    exact Nat.mod_lt _ (pow_pos (by omega) _)
  calc
    packed B xs = encode B 81 (unpack B (packed B xs)) := (encode_small B 81 _ small).symm
    _ = encode B 81 (lanes xs) := by
      unfold encode
      refine Finset.sum_congr rfl fun i hi => ?_
      have lt := Finset.mem_range.mp hi
      have eq := packed_digit B h xs big (i/9) (i%9) (by omega) (by omega)
      rw [show 9*(i/9)+i%9 = i by omega] at eq
      simp only [eq, lanes, lt, true_and]

#print axioms step_bits
#print axioms packed_encode

private theorem step_mul (B A E L : ℕ) :
    step B A E L = A * (1 + L*B^9 + E*B^10) % B^81 := by
  rw [step, Nat.mul_add, Nat.mul_add, Nat.mul_one,
    ← Nat.mul_assoc A L, ← Nat.mul_assoc A E, Nat.mul_comm A L, Nat.mul_comm A E]

theorem step_comm (B A E L F M : ℕ) :
    step B (step B A E L) F M = step B (step B A F M) E L := by
  simp only [step_mul, Nat.mod_mul_mod]
  rw [mul_right_comm]

/-- The packed word is independent of the order in which slots are visited. -/
theorem packed_perm (B : ℕ) {xs ys : Rates} (h : List.Perm xs ys) :
    packed B xs = packed B ys := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    obtain ⟨a,b⟩ := x
    rw [packed, packed, ih]
  | swap x y xs =>
    obtain ⟨a,b⟩ := x
    obtain ⟨c,d⟩ := y
    exact step_comm B (packed B xs) a b c d
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem packed_repeat (B E L n : ℕ) (xs : Rates) :
    Nat.rec (motive := fun _ => ℕ) (packed B xs) (fun _ v => step B v E L) n =
      packed B (List.replicate n (E,L) ++ xs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, packed, ← ih] <;> rfl

#print axioms packed_perm
#print axioms packed_repeat

open Finset

/-- The cropped profile keeps at most the full coefficient mass. -/
theorem sum_lanes_le (xs : Rates) : (∑ i ∈ range 81, lanes xs i) ≤ mass xs := by
  let P := gridPoly xs
  have lane (i : ℕ) (hi : i < 81) : lanes xs i = P.coeff i := by
    have h := grid_matches xs (i/9) (by omega) (i%9) (by omega)
    rw [show 9*(i/9)+i%9 = i by omega] at h
    simpa only [lanes, hi, true_and, P] using h.symm
  have total := eval_eq_sum_range' (p := P) (n := P.natDegree + 81) (by omega) 1
  simp only [one_pow, mul_one] at total
  calc
    (∑ i ∈ range 81, lanes xs i) = ∑ i ∈ range 81, P.coeff i :=
      sum_congr rfl fun i hi => lane i (mem_range.mp hi)
    _ ≤ ∑ i ∈ range (P.natDegree + 81), P.coeff i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
    _ = mass xs := total.symm.trans (mass_eq xs)

#print axioms sum_lanes_le
end Uniform2754.LightSlotGrid

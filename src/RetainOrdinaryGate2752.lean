import RetainPackedWalk2752
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Oldest-count aggregation from RetainOrdinaryGate2752. -/
namespace RetainPacked2752.OrdinaryGate
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

def P (s E L : ℕ) := 1 + 2*s*(E+L)

def old (s E L z t : ℕ) :=
  palette (eraseThree t) z fun c =>
    1 + (2 * (if t = 3 ∧ c = 2 then 1 else c)) * s * E + 2*s*L

abbrev Weights := ℕ → ℕ → ℕ

def row (w : Weights) (s E L z : ℕ) :=
  if z = 0 then w 0 0 * old s E L 0 0 else
  w z 0 * old s E L z 0 + w z 1 * old s E L z 1 +
  w z 2 * old s E L z 2 + w z 3 * old s E L z 3

def a (w : Weights) (z : ℕ) :=
  if z = 0 then w 0 0 else w z 0 + w z 1 + w z 2 + w z 3

def b (w : Weights) (s i : ℕ) :=
  2*s*(w (i+1) 1 + (if i = 0 then 3 else 4)*w (i+1) 2 + 3*w (i+1) 3)

def c (w : Weights) (s i : ℕ) := 12*s^2*w (i+2) 2

theorem row_zero (w : Weights) (s E L : ℕ) : row w s E L 0 = a w 0 := by
  simp [row, old, palette, eraseThree, a]

theorem row_one (w : Weights) (s E L : ℕ) :
    row w s E L 1 = a w 1 * P s E L + E * b w s 0 := by
  simp [row, old, palette, eraseThree, a, P, b]
  ring

theorem row_two (w : Weights) (s E L i : ℕ) :
    row w s E L (i+2) = a w (i+2) * P s E L ^ (i+2) +
      E * b w s (i+1) * P s E L ^ (i+1) + E^2 * c w s i * P s E L ^ i := by
  simp [row, old, palette, eraseThree, a, P, b, c, pow_succ]
  ring

def horner (p B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => B * horner p B f n + f (n+1) * p^(n+1)

def direct (w : Weights) (s E L B n : ℕ) :=
  ∑ z ∈ range (n+1), row w s E L z * B^(n-z)

theorem direct_succ (w : Weights) (s E L B n : ℕ) :
    direct w s E L B (n+1) = B * direct w s E L B n + row w s E L (n+1) := by
  unfold direct
  rw [sum_range_succ, mul_sum, Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro z hz
  have hz' := mem_range.mp hz
  rw [show n+1-z = n-z+1 by omega, pow_succ]
  ac_rfl

def gathered (w : Weights) (s E L B n : ℕ) :=
  let p := P s E L
  horner p B (a w) n +
    (if n = 0 then 0 else E * horner p B (b w s) (n-1)) +
    (if n ≤ 1 then 0 else E^2 * horner p B (c w s) (n-2))

theorem gathered_eq (w : Weights) (s E L B n : ℕ) :
    gathered w s E L B n = direct w s E L B n := by
  induction n with
  | zero => simp [direct, gathered, horner, row_zero]
  | succ n ih =>
    rw [direct_succ, ← ih]
    match n with
    | 0 =>
      rw [row_one]
      simp [gathered, horner, add_assoc]
    | 1 =>
      rw [row_two w s E L 0]
      simp [gathered, horner]
      ring
    | i+2 =>
      rw [row_two w s E L (i+1)]
      simp [gathered, horner]
      ring

def younger (v : State) (s E L : ℕ) :=
  palette (eraseThree v.ty) v.y fun j =>
    1 + enter 2 0 (trim v 2 j) * s * E + enter 2 2 (trim v 2 j) * s * L

def spare (u d E L : ℕ) := 1 + num u d * E + num u d * L

def openings (v : State) (q : ℕ) := q-v.k-v.x-v.y

theorem split_mass (v : State) (u d q E L z t : ℕ) :
    blockMass {v with z := z, tz := t} u d q E L =
      younger v (den u d / 4096) E L * old (den u d / 4096) E L z t *
      spare u d E L ^ (openings v q - z) := by
  simp [blockMass, younger, old, trim, enter, spare, openings]

def combined (v : State) (w : Weights) (u d q E L : ℕ) :=
  let s := den u d / 4096
  younger v s E L * gathered w s E L (spare u d E L) (openings v q)

theorem combined_eq (v : State) (w : Weights) (u d q E L : ℕ) :
    combined v w u d q E L =
      ∑ z ∈ range (openings v q + 1), ∑ t ∈ range (if z = 0 then 1 else 4),
        w z t * blockMass {v with z := z, tz := t} u d q E L := by
  unfold combined
  simp only [gathered_eq, direct, mul_sum, split_mass]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z = 0
  · subst z
    simp only [row, if_true, sum_range_one]
    ac_rfl
  · simp only [row, if_neg hz, sum_range_succ, range_zero, sum_empty, zero_add]
    ring

end RetainPacked2752.OrdinaryGate

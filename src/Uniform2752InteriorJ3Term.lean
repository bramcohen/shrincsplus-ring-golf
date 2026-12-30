import Uniform2752InteriorJ3Batch

/-! One packed level term (InteriorLoadBound2752 sections 3 and 4). The lanes
are the rates `R` inside `[lo, hi)`, each carrying the falling factorial of
length `t`, the others zero. `pterm` returns the packed ceilings of `A x / Z`,
or `none` when a runtime check fails. `pterm_eq`: on `some`, lane by lane the
ceilings, each below `2 ^ V`. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef

/-- The masked falling factorials. -/
def masked (R : List Nat) (lo hi t : Nat) : List Nat :=
  R.map fun r => if lo ≤ r ∧ r < hi then falling r t else 0

/-- The first shift of the menu that holds `n`. -/
def shiftFor (menu : List Nat) (n : Nat) : Nat := (menu.find? fun s => decide (n ≤ 2 ^ s)).getD 0

/-- One packed term. -/
def pterm (W V : Nat) (menu R : List Nat) (A Z lo hi t : Nat) : Option Nat :=
  let xs := masked R lo hi t
  let x0 := xs.foldl max 0
  if x0 = 0 then some 0 else
  let s := shiftFor menu (x0 * Z)
  let C := A * 2 ^ s / Z
  if 0 < Z ∧ x0 * Z ≤ 2 ^ s ∧ x0 * C + (2 ^ s - 1) < 2 ^ (s + V) ∧ s + V ≤ W then
    some (((pk W xs * C + (2 ^ s - 1) * pk W (List.replicate xs.length 1)) >>> s) &&&
      ((2 ^ V - 1) * pk W (List.replicate xs.length 1)))
  else none

theorem le_foldl_max : ∀ (xs : List Nat) (a : Nat), a ≤ xs.foldl max a := by
  intro xs
  induction xs with
  | nil => intro a; exact le_rfl
  | cons x xs ih => intro a; exact le_trans (le_max_left a x) (ih _)

theorem mem_le_foldl_max : ∀ (xs : List Nat) (a x : Nat), x ∈ xs → x ≤ xs.foldl max a := by
  intro xs
  induction xs with
  | nil => intro a x h; simp at h
  | cons y xs ih =>
    intro a x h
    rcases List.mem_cons.mp h with rfl | h
    · exact le_trans (le_max_right a x) (le_foldl_max xs _)
    · exact ih _ x h

theorem pk_zeros (W : Nat) : ∀ (xs : List Nat), (∀ x ∈ xs, x = 0) → pk W xs = 0 := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    simp only [pk, h x (by simp), ih fun y hy => h y (by simp [hy]), Nat.mul_zero, Nat.add_zero]

theorem ceildiv_zero (Z : Nat) : ceildiv 0 Z = 0 := by
  unfold ceildiv
  rcases Nat.eq_zero_or_pos Z with h | h
  · subst h; rfl
  · exact Nat.div_eq_of_lt (by omega)

theorem pterm_eq (W V : Nat) (menu R : List Nat) (A Z lo hi t P : Nat)
    (h : pterm W V menu R A Z lo hi t = some P) (hW : 0 < W) :
    P = pk W ((masked R lo hi t).map fun x => ceildiv (A * x) Z) ∧
      ∀ x ∈ masked R lo hi t, ceildiv (A * x) Z < 2 ^ V := by
  unfold pterm at h
  simp only at h
  set xs := masked R lo hi t
  set x0 := xs.foldl max 0
  have hle : ∀ x ∈ xs, x ≤ x0 := fun x hx => mem_le_foldl_max xs 0 x hx
  by_cases h0 : x0 = 0
  · rw [if_pos h0] at h
    cases h
    have z : ∀ x ∈ xs, x = 0 := fun x hx => by have := hle x hx; omega
    refine ⟨?_, ?_⟩
    · symm; apply pk_zeros
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [z x hx, Nat.mul_zero, ceildiv_zero]
    · intro x hx; rw [z x hx, Nat.mul_zero, ceildiv_zero]; positivity
  · rw [if_neg h0] at h
    set s := shiftFor menu (x0 * Z)
    split_ifs at h with hc
    cases h
    obtain ⟨hZ, hs, hy, hsv⟩ := hc
    have each : ∀ x ∈ xs, x * (A * 2 ^ s / Z) + (2 ^ s - 1) < 2 ^ (s + V) := by
      intro x hx
      have := Nat.mul_le_mul_right (A * 2 ^ s / Z) (hle x hx)
      omega
    have val : ∀ x ∈ xs, ((x * (A * 2 ^ s / Z) + (2 ^ s - 1)) >>> s) % 2 ^ V = ceildiv (A * x) Z ∧
        ceildiv (A * x) Z < 2 ^ V := by
      intro x hx
      have lt : (x * (A * 2 ^ s / Z) + (2 ^ s - 1)) / 2 ^ s < 2 ^ V := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm V]; exact each x hx
      have cb := ceil_batch A x Z s hZ (le_trans (Nat.mul_le_mul_right Z (hle x hx)) hs)
      rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt lt, cb]
      exact ⟨rfl, cb ▸ lt⟩
    refine ⟨?_, fun x hx => (val x hx).2⟩
    rw [pk_ceil W s V (A * 2 ^ s / Z) hW hsv xs fun x hx =>
      lt_of_lt_of_le (each x hx) (Nat.pow_le_pow_right (by norm_num) hsv)]
    congr 1
    exact List.map_congr_left fun x hx => (val x hx).1

end Uniform2752InteriorJ3

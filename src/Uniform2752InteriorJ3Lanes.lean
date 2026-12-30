import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Packed naturals with lanes of `W` bits (InteriorLoadBound2752 section 4).
`pk W xs` packs a list, lowest lane first. The bit of lane `j` at place `b < W`
is the bit `b` of the lane (`testBit_pk`), so bitwise operations act lane by
lane, and sums and scalar products act lane by lane while no lane carries. -/

namespace Uniform2752InteriorJ3

def pk (W : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2 ^ W * pk W xs

/-- All lanes fit in `W` bits. -/
def Fits (W : Nat) (xs : List Nat) : Prop := ∀ x ∈ xs, x < 2 ^ W

theorem testBit_low {W x i : Nat} (hx : x < 2 ^ W) (hi : W ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hi))

theorem pk_div (W x r : Nat) (hx : x < 2 ^ W) : (x + 2 ^ W * r) / 2 ^ W = r := by
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem pk_mod (W x r : Nat) (hx : x < 2 ^ W) : (x + 2 ^ W * r) % 2 ^ W = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

/-- The bits of a packed number. -/
theorem testBit_pk (W : Nat) : ∀ (xs : List Nat), Fits W xs → ∀ j b, b < W →
    (pk W xs).testBit (W * j + b) = (xs.getD j 0).testBit b := by
  intro xs
  induction xs with
  | nil => intro _ j b _; simp [pk]
  | cons x xs ih =>
    intro hf j b hb
    have hx : x < 2 ^ W := hf x (by simp)
    have hr : Fits W xs := fun y hy => hf y (by simp [hy])
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, pk, List.getD_cons_zero]
      have e : (x + 2 ^ W * pk W xs).testBit b = ((x + 2 ^ W * pk W xs) % 2 ^ W).testBit b := by
        rw [Nat.testBit_mod_two_pow]; simp [hb]
      rw [e, pk_mod W x _ hx]
    | succ j =>
      simp only [pk, List.getD_cons_succ]
      rw [show W * (j + 1) + b = (W * j + b) + W by ring, ← Nat.testBit_div_two_pow,
        pk_div W x _ hx]
      exact ih hr j b hb

theorem pk_lt (W : Nat) : ∀ (xs : List Nat), Fits W xs → pk W xs < 2 ^ (W * xs.length) := by
  intro xs
  induction xs with
  | nil => intro _; simp [pk]
  | cons x xs ih =>
    intro hf
    have hx : x < 2 ^ W := hf x (by simp)
    have := ih fun y hy => hf y (by simp [hy])
    simp only [pk, List.length_cons, Nat.mul_succ, pow_add]
    have : 2 ^ W * pk W xs + 2 ^ W ≤ 2 ^ W * 2 ^ (W * xs.length) := by
      have : pk W xs + 1 ≤ 2 ^ (W * xs.length) := this
      nlinarith [Nat.two_pow_pos W]
    rw [mul_comm (2 ^ (W * xs.length))]
    omega

/-- Equality with a packed number from its bits, lane by lane. -/
theorem eq_pk (W : Nat) (hW : 0 < W) (xs : List Nat) (hf : Fits W xs) (X : Nat)
    (hX : X < 2 ^ (W * xs.length))
    (hb : ∀ j b, j < xs.length → b < W → X.testBit (W * j + b) = (xs.getD j 0).testBit b) :
    X = pk W xs := by
  apply Nat.eq_of_testBit_eq
  intro i
  obtain ⟨j, b, hbW, rfl⟩ : ∃ j b, b < W ∧ i = W * j + b :=
    ⟨i / W, i % W, Nat.mod_lt _ hW, (Nat.div_add_mod i W).symm⟩
  by_cases hj : j < xs.length
  · rw [hb j b hj hbW, testBit_pk W xs hf j b hbW]
  · have hi : W * xs.length ≤ W * j + b := by
      have := Nat.mul_le_mul_left W (Nat.le_of_not_lt hj); omega
    rw [testBit_low hX hi, testBit_low (pk_lt W xs hf) hi]

theorem getD_zipWith (op : Nat → Nat → Nat) (xs ys : List Nat) (h : xs.length = ys.length) (j : Nat)
    (hj : j < xs.length) :
    (List.zipWith op xs ys).getD j 0 = op (xs.getD j 0) (ys.getD j 0) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_zipWith]; omega), List.getElem_zipWith,
    List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]

/-- Lanes combine bit by bit. -/
theorem pk_bitwise (W : Nat) (hW : 0 < W) (f : Bool → Bool → Bool) (hf0 : f false false = false)
    (op : Nat → Nat → Nat) (hop : ∀ x y i, (op x y).testBit i = f (x.testBit i) (y.testBit i))
    (xs ys : List Nat) (hl : xs.length = ys.length) (hx : Fits W xs) (hy : Fits W ys)
    (hz : Fits W (List.zipWith op xs ys)) :
    op (pk W xs) (pk W ys) = pk W (List.zipWith op xs ys) := by
  apply eq_pk W hW _ hz
  · apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [hop, testBit_low (pk_lt W xs hx) (by simpa [hl] using hi),
      testBit_low (pk_lt W ys hy) (by simpa [hl] using hi), hf0]
  · intro j b hj hb
    rw [hop, testBit_pk W xs hx j b hb, testBit_pk W ys hy j b hb]
    simp only [List.length_zipWith] at hj
    rw [getD_zipWith op xs ys hl j (by omega), hop]

theorem pk_add (W : Nat) : ∀ (xs ys : List Nat), xs.length = ys.length →
    pk W xs + pk W ys = pk W (List.zipWith (· + ·) xs ys) := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys <;> simp_all [pk]
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [pk, List.zipWith_cons_cons]
      rw [← ih ys (by simpa using h)]
      ring

theorem pk_mul (W C : Nat) : ∀ (xs : List Nat), pk W xs * C = pk W (xs.map (· * C)) := by
  intro xs
  induction xs with
  | nil => simp [pk]
  | cons x xs ih => simp only [pk, List.map_cons]; rw [← ih]; ring

theorem pk_sub (W : Nat) (xs ys : List Nat) (h : xs.length = ys.length)
    (hle : ∀ j, ys.getD j 0 ≤ xs.getD j 0) :
    pk W xs - pk W ys = pk W (List.zipWith (· - ·) xs ys) := by
  have e : pk W (List.zipWith (· - ·) xs ys) + pk W ys = pk W xs := by
    rw [pk_add W _ _ (by simp [h])]
    congr 1
    apply List.ext_getElem (by simp [h])
    intro n h1 h2
    simp only [List.getElem_zipWith]
    have := hle n
    rw [List.getD_eq_getElem _ _ (by simp at h1; omega), List.getD_eq_getElem _ _ (by simp at h1; omega)] at this
    omega
  omega

end Uniform2752InteriorJ3

import Uniform2752InteriorJointInversion

/-! JointDigits2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
abbrev Atom := Fin 16 × Nat × Nat
def emit (B : Nat) (xs : List Atom) :=
  xs.map fun x => (x.1, x.2.2 * B ^ x.2.1)
def counts (h : Nat) (xs : List Atom) :=
  xs.map fun x => (x.1, if x.2.1 = h then x.2.2 else 0)
private def down (xs : List Atom) :=
  xs.map fun x => (x.1, x.2.1 - 1, if x.2.1 = 0 then 0 else x.2.2)
private def total (xs : List Atom) := (xs.map fun x => x.2.2).sum

private theorem smaller (xs : List Atom) (d i : Nat) :
    mass (counts 0 xs) d i ≤ total xs ∧ total (down xs) ≤ total xs := by
  induction xs with
  | nil => simp [total,mass,counts,down]
  | cons x xs ih =>
    rcases x with ⟨j,e,w⟩
    simp only [mass, counts, total, down, List.map_cons, List.sum_cons] at ih ⊢
    unfold hit at ih ⊢
    split <;> split <;> simp only [Nat.one_mul, Nat.zero_mul] <;> omega

private theorem decomp (xs : List Atom) (B d i : Nat) :
    mass (emit B xs) d i =
      mass (counts 0 xs) d i + B * mass (emit B (down xs)) d i := by
  induction xs with
  | nil => simp [emit,counts,down,mass]
  | cons x xs ih =>
    rcases x with ⟨j,e,w⟩
    simp only [mass, counts, emit, down, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Nat.mul_add]
    cases e <;> simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_one, Nat.succ_ne_zero, if_true, if_false, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_assoc, Nat.succ_sub_one]
    rw [Nat.add_left_comm, ← Nat.mul_assoc w, ← Nat.mul_assoc (hit _ _ _), Nat.mul_comm _ B]

private theorem lower (xs : List Atom) (h : Nat) : counts h (down xs) = counts (h+1) xs := by
  simp only [down,counts,List.map_map]
  apply List.map_congr_left
  rintro ⟨j,e,w⟩ _
  cases e <;> simp

private theorem digit (xs : List Atom) (B d i h : Nat) (hb : total xs < B) :
    mass (emit B xs) d i / B^h % B = mass (counts h xs) d i := by
  induction h generalizing xs with
  | zero =>
    rw [Nat.pow_zero, Nat.div_one, decomp, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (smaller xs d i).1 hb)]
  | succ h ih =>
    obtain ⟨h₀,h₁⟩ := smaller xs d i
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, decomp, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (Nat.lt_of_le_of_lt h₀ hb), Nat.zero_add, ih (down xs) (by omega), lower]

theorem readMass (xs : List Atom) (s d i h : Nat)
    (bound : (xs.map fun x => x.2.2).sum < 2^s) :
    (mass (emit (2^s) xs) d i >>> (s*h)) % 2^s = mass (counts h xs) d i := by
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  exact digit xs _ d i h bound

#print axioms readMass

theorem readCut (x s h a : Nat) (ha : h ≤ a) :
    ((x % 2^(s*(a+1))) >>> (s*h)) % 2^s = (x >>> (s*h)) % 2^s := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have t : s*(a+1) = s*h + s*((a-h)+1) := by
    rw [← Nat.left_distrib, ← Nat.add_assoc, Nat.add_sub_of_le ha]
  rw [t, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.mul_succ, Nat.pow_add, Nat.mul_comm _ (2^s),
    Nat.mod_mul_right_mod]
#print axioms readCut
end Uniform2752InteriorBandCore.Exact

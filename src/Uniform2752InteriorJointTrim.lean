import Uniform2752InteriorJointDigits

/-! JointTrim2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
def weight (xs : List Atom) := (xs.map fun x => x.2.2).sum
def trim (a : Nat) (xs : List Atom) := xs.filter fun x => x.2.1 ≤ a

theorem trimWeight (a : Nat) (xs : List Atom) : weight (trim a xs) ≤ weight xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases h : x.2.1 ≤ a
    · simp [weight,trim,h] at ih ⊢; exact ih
    · simp [weight,trim,h] at ih ⊢; omega

private theorem consMass (x : Atom) (xs : List Atom) (B d i : Nat) :
    mass (emit B (x :: xs)) d i =
      hit x.1.val d i * (x.2.2 * B^x.2.1) + mass (emit B xs) d i := by
  simp [mass,emit]

private theorem trimBound (xs : List Atom) (a B d i : Nat) (hb : 0 < B) :
    mass (emit B (trim a xs)) d i ≤ weight xs * B^a := by
  induction xs with
  | nil => simp [mass,emit,trim,weight]
  | cons x xs ih =>
    have hw : weight (x :: xs) = x.2.2 + weight xs := by simp [weight]
    rw [hw, Nat.add_mul]
    by_cases h : x.2.1 ≤ a
    · have ht : trim a (x :: xs) = x :: trim a xs := by simp [trim,h]
      rw [ht, consMass]
      apply Nat.add_le_add _ ih
      unfold hit
      split
      · rw [Nat.one_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb h)
      · simp
    · have ht : trim a (x :: xs) = trim a xs := by simp [trim,h]
      rw [ht]; omega

private theorem trimMod (xs : List Atom) (a B d i : Nat) :
    mass (emit B xs) d i % B^(a+1) = mass (emit B (trim a xs)) d i % B^(a+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [consMass]
    by_cases h : x.2.1 ≤ a
    · have ht : trim a (x :: xs) = x :: trim a xs := by simp [trim,h]
      rw [ht, consMass, Nat.add_mod, ih, ← Nat.add_mod]
    · have ht : trim a (x :: xs) = trim a xs := by simp [trim,h]
      have hd : B^(a+1) ∣ hit x.1.val d i * (x.2.2 * B^x.2.1) :=
        Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd
          (Nat.pow_dvd_pow B (by omega)) _) _
      rw [ht, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod, ih]

theorem trimMass (xs : List Atom) (a B d i : Nat) (hb : weight xs < B) :
    mass (emit B xs) d i % B^(a+1) = mass (emit B (trim a xs)) d i := by
  have h : 0 < B := by omega
  rw [trimMod, Nat.mod_eq_of_lt]
  rw [Nat.pow_succ']
  exact Nat.lt_of_le_of_lt (trimBound xs a B d i h)
    (Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos h))

#print axioms trimMass
#print axioms trimWeight

private theorem trimAppend (xs ys : List Atom) (a B d i : Nat) :
    mass (emit B (trim a (xs ++ ys))) d i =
      mass (emit B (trim a xs)) d i + mass (emit B (trim a ys)) d i := by
  simp [mass,emit,trim]

private theorem permSum {l r : List Nat} (h : l.Perm r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp [Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem groupTrim {α : Type} (l : List α) (obs : α → List Atom) (xs : List Atom)
    (a B d i : Nat) (hb : weight xs < B) (hp : (l.flatMap obs).Perm xs) :
    (l.map fun v => mass (emit B (obs v)) d i % B^(a+1)).sum =
      mass (emit B (trim a xs)) d i := by
  have he : weight (l.flatMap obs) = weight xs := permSum (hp.map fun x => x.2.2)
  have ht : mass (emit B (trim a (l.flatMap obs))) d i =
      mass (emit B (trim a xs)) d i :=
    permSum (((hp.filter _).map _).map _)
  rw [← ht]
  rw [← he] at hb
  clear he ht hp
  induction l with
  | nil => simp [mass,trim,emit]
  | cons v vs ih =>
    rw [List.flatMap_cons] at hb ⊢
    have hw : weight (obs v ++ vs.flatMap obs) = weight (obs v) + weight (vs.flatMap obs) :=
      by simp [weight]
    rw [hw] at hb
    rw [List.map_cons, List.sum_cons, trimMass _ _ _ _ _ (by omega),
      trimAppend, ih (by omega)]
#print axioms groupTrim
end Uniform2752InteriorBandCore.Exact

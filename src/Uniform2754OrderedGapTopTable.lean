import Uniform2754OrderedGapSlice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Arrival
open Polynomial Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 2600000

/-- The stored row bounds a scaled prefix of the polynomial. -/
def Prefix (D m : ℕ) (P : ℕ[X]) (A : ℕ → ℕ) :=
  ∀ p < m, P.coeff p * (2^68 * 32^p) ≤ A p * D^p

structure Advance (D m h : ℕ) (A B : ℕ → ℕ) : Prop where
  zero : A 0 ≤ B 0
  succ : ∀ p, p+1 < m → A (p+1)*D + A p*(32*h) ≤ B (p+1)*D

variable {D m h : ℕ} {A B : ℕ → ℕ} {P : ℕ[X]}

theorem initial : Prefix D m 1 (fun p => if p=0 then 2^68 else 0) := by
  intro p _
  cases p <;> simp [coeff_one]

theorem Prefix.advance (e : Prefix D m P A) (a : Advance D m h A B) :
    Prefix D m (line h * P) B := by
  intro p hp
  rw [line,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul]
  cases p with
  | zero =>
    simp only [coeff_X_mul_zero,mul_zero,add_zero]
    exact (e 0 hp).trans (Nat.mul_le_mul_right _ a.zero)
  | succ p =>
    rw [coeff_X_mul]
    have one := e (p+1) hp
    have two := Nat.mul_le_mul_right (32*h) (e p (by omega))
    calc
      _ = P.coeff (p+1) * (2^68 * 32^(p+1)) +
          P.coeff p * (2^68 * 32^p) * (32*h) := by ring
      _ ≤ A (p+1)*D^(p+1) + A p*D^p*(32*h) := Nat.add_le_add one two
      _ = (A (p+1)*D + A p*(32*h))*D^p := by ring
      _ ≤ B (p+1)*D*D^p := Nat.mul_le_mul_right _ (a.succ p hp)
      _ = _ := by ring

theorem Prefix.repeat_line {k : ℕ} (e : Prefix D m P A)
    (rows : ℕ → ℕ → ℕ) (start : rows 0 = A)
    (step : ∀ i < k, Advance D m h (rows i) (rows (i+1))) :
    Prefix D m (line h ^ k * P) (rows k) := by
  induction k with
  | zero => simpa only [pow_zero,one_mul,start] using e
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (ih fun j hj => step j (by omega)).advance (step k (by omega))

/-- The three passes occur in the same order as the coefficient generator. -/
theorem table_top (n u a : ℕ) (w : Paired.Window)
    (F L H : ℕ → ℕ → ℕ)
    (f0 : F 0 = fun p => if p=0 then 2^68 else 0)
    (f : ∀ i < n-w.k-w.x-w.y-w.z, Advance (den u a) m (num u a) (F i) (F (i+1)))
    (l0 : L 0 = F (n-w.k-w.x-w.y-w.z))
    (l : ∀ i < w.z-bit w.tz, Advance (den u a) m (unit u a) (L i) (L (i+1)))
    (h0 : H 0 = L (w.z-bit w.tz))
    (h : ∀ i < bit w.ty+bit w.tz, Advance (den u a) m (4*unit u a) (H i) (H (i+1))) :
    Prefix (den u a) m (top n u a w) (H (bit w.ty+bit w.tz)) := by
  have e := initial.repeat_line F f0 f
  have b := e.repeat_line L l0 l
  have c := b.repeat_line H h0 h
  simpa only [top,mul_assoc,mul_one] using c

#print axioms table_top
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Arrival

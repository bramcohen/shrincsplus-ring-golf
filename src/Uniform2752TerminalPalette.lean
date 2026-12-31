import Uniform2754ChainRadiusProofJointShiftArrPoly

/-! Natural polynomial dominance for the refined age palettes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate
open Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def peakTag (n : ℕ) : ℕ := if n = 0 then 0 else 2

def peakWindow (q k y : ℕ) : Window :=
  ⟨k,0,y,q-k-y,0,peakTag y,peakTag (q-k-y)⟩

def Below (P Q : Polynomial ℕ) : Prop := ∃ R, Q = P + R

variable {P Q R S : Polynomial ℕ}

theorem Below.refl (P : Polynomial ℕ) : Below P P := ⟨0, (add_zero P).symm⟩

theorem Below.trans (h : Below P Q) (g : Below Q R) : Below P R := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := g
  exact ⟨a+b, add_assoc _ _ _⟩

theorem Below.mul (h : Below P Q) (g : Below R S) : Below (P*R) (Q*S) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := g
  exact ⟨P*b+a*R+a*b, by ring⟩

theorem Below.pow (h : Below P Q) (n : ℕ) : Below (P^n) (Q^n) := by
  induction n with
  | zero => simpa only [pow_zero] using Below.refl (1 : Polynomial ℕ)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

theorem Below.coeff_le (h : Below P Q) (r : ℕ) : P.coeff r ≤ Q.coeff r := by
  obtain ⟨a, rfl⟩ := h
  rw [coeff_add]
  exact Nat.le_add_right _ _

def aged (F : ℕ → Polynomial ℕ) (n t : ℕ) :=
  palette (eraseThree t) n (fun c => F (if t = 3 ∧ c = 2 then 1 else c))

def bestAge (F : ℕ → Polynomial ℕ) (n : ℕ) := aged F n (peakTag n)

theorem age_zero (F : ℕ → Polynomial ℕ) : bestAge F 0 = 1 := by
  simp [bestAge, peakTag, aged, palette, eraseThree]

theorem age_one (F : ℕ → Polynomial ℕ) : bestAge F 1 = F 4 := by
  norm_num [bestAge, peakTag, aged, palette, eraseThree]

theorem age_many (F : ℕ → Polynomial ℕ) (j : ℕ) :
    bestAge F (j+2) = F 1 ^ j * (F 2 * F 4) := by
  have h : min 2 (j+2) = 2 := by omega
  simp [bestAge, peakTag, aged, palette, eraseThree, h]

theorem age_peak (F : ℕ → Polynomial ℕ)
    (h12 : Below (F 1) (F 2)) (h24 : Below (F 2) (F 4))
    (n t : ℕ) (ht : t < 4) (e : n = 0 → t = 0) :
    Below (aged F n t) (bestAge F n) := by
  have h14 := h12.trans h24
  match n with
  | 0 =>
    rw [e rfl]
    exact Below.refl _
  | 1 =>
    rw [age_one]
    interval_cases t <;> norm_num [aged, palette, eraseThree] <;>
      first | exact h14 | exact h24 | exact Below.refl _
  | j+2 =>
    have hm : min 2 (j+2) = 2 := by omega
    have hn : min 1 (j+2) = 1 := by omega
    have hp := Below.refl (F 1 ^ j)
    rw [age_many]
    interval_cases t
    · simpa [aged, palette, eraseThree, pow_add, pow_two, mul_assoc] using
        hp.mul (h12.mul h14)
    · simpa [aged, palette, eraseThree, hn, pow_succ, mul_assoc] using
        hp.mul (h12.mul h24)
    · simpa [aged, palette, eraseThree, hm] using hp.mul ((Below.refl (F 2)).mul (Below.refl (F 4)))
    · simpa [aged, palette, eraseThree, hm] using hp.mul (h12.mul (Below.refl (F 4)))

theorem age_clip (F : ℕ → Polynomial ℕ) (n : ℕ) :
    bestAge F n = bestAge F (min n 2) * F 1 ^ (n-2) := by
  match n with
  | 0 => simp
  | 1 => norm_num
  | j+2 =>
    rw [show min (j+2) 2 = 2 by omega, age_many, age_many F 0]
    simp [mul_comm]

theorem age_extend (F : ℕ → Polynomial ℕ)
    (h12 : Below (F 1) (F 2)) (h24 : Below (F 2) (F 4)) (n t : ℕ) :
    Below (bestAge F n * F 1 ^ t) (bestAge F (n+t)) := by
  have step (j : ℕ) : Below (bestAge F j * F 1) (bestAge F (j+1)) := by
    match j with
    | 0 => simpa only [age_zero, one_mul, age_one] using h12.trans h24
    | 1 =>
      rw [age_one, age_many F 0, pow_zero, one_mul, mul_comm (F 4)]
      exact h12.mul (Below.refl _)
    | j+2 =>
      rw [age_many, age_many F (j+1), pow_succ, mul_right_comm]
      exact Below.refl _
  induction t with
  | zero => simpa using Below.refl (bestAge F n)
  | succ t ih =>
    rw [pow_succ, ← mul_assoc]
    exact (ih.mul (Below.refl _)).trans (step (n+t))

#print axioms Below.refl
#print axioms Below.trans
#print axioms Below.mul
#print axioms Below.pow
#print axioms Below.coeff_le
#print axioms age_zero
#print axioms age_one
#print axioms age_many
#print axioms age_peak
#print axioms age_clip
#print axioms age_extend

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate

import Uniform2752TerminalScale

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1200000

def badges (a b c : ℕ × ℕ) : ℕ → Factors
  | 0 => []
  | 1 => [c]
  | j+2 => List.replicate j a ++ [b,c]

def peakFactors (n y : ℕ) : Factors :=
  badges (0,2) (0,4) (8,8) y ++ badges (2,2) (4,2) (8,2) (n-y)

theorem badges_length (a b c : ℕ × ℕ) (n : ℕ) :
    (badges a b c n).length = n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | j+2 => simp [badges]

theorem peakFactors_length (n y : ℕ) (hy : y ≤ n) :
    (peakFactors n y).length = n := by
  rw [peakFactors, List.length_append, badges_length, badges_length, Nat.add_sub_of_le hy]

theorem weighted_append (q d : ℕ) (xs ys : Factors) :
    weighted q d (xs ++ ys) = weighted q d xs * weighted q d ys := by
  induction xs with
  | nil => simp [weighted]
  | cons f fs ih => rw [List.cons_append, weighted, ih, weighted q d (f :: fs), mul_assoc]

theorem weighted_replicate (q d n : ℕ) (a : ℕ × ℕ) :
    weighted q d (List.replicate n a) = twoRates q (a.1*d) (a.2*d) ^ n := by
  induction n with
  | zero => simp [weighted]
  | succ n ih => rw [List.replicate_succ, weighted, ih, pow_succ']

private theorem weighted_badges (q d : ℕ) (a b c : ℕ × ℕ) (F : ℕ → Polynomial ℕ)
    (ha : F 1 = twoRates q (a.1*d) (a.2*d))
    (hb : F 2 = twoRates q (b.1*d) (b.2*d))
    (hc : F 4 = twoRates q (c.1*d) (c.2*d)) (n : ℕ) :
    bestAge F n = weighted q d (badges a b c n) := by
  match n with
  | 0 => rw [age_zero, badges, weighted]
  | 1 => rw [age_one, hc, badges, weighted, weighted, mul_one]
  | j+2 =>
    rw [age_many, ha, hb, hc, badges, weighted_append, weighted_replicate]
    simp only [weighted, mul_one]

theorem peak_weighted (u b q k y : ℕ) :
    arrivalPoly (peakWindow q k y) u b q =
      weighted q (den u b / 4096) (peakFactors (q-k) y) := by
  rw [arrival_peak, peakFactors, weighted_append]
  exact congrArg₂ (· * ·)
    (weighted_badges q (den u b / 4096) (0,2) (0,4) (8,8) (ageRate u b q 2)
      rfl rfl rfl y)
    (weighted_badges q (den u b / 4096) (2,2) (4,2) (8,2) (ageRate u b q 3)
      rfl rfl rfl (q-k-y))

#print axioms badges_length
#print axioms peakFactors_length
#print axioms weighted_append
#print axioms weighted_replicate
#print axioms weighted_badges
#print axioms peak_weighted

end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate

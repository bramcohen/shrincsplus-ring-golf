import Uniform2754CarrierFifthRaw

/-! Restore the checked dyadic scale of one day-16 shift cell. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
open Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
variable {n : ℕ}

def raw (rs : List Bundle) (i t d : ℕ) :=
  (rs.map fun r => r.physical i t d).sum

def billed (rs : List Bundle) (H i t d : ℕ) :=
  (rs.map fun r => r.charge H i t d).sum

theorem raw_eq (rs : List Bundle) (H i t d : ℕ) (ok : ∀ r ∈ rs, r.a ≤ H) :
    raw rs i t d * Bundle.unit H = (billed rs H i t d : ℚ) := by
  induction rs with
  | nil => simp [raw,billed]
  | cons r rs ih =>
    simp only [raw,billed,List.map_cons,List.sum_cons,add_mul,Nat.cast_add] at ih ⊢
    rw [Bundle.charge_eq r H i t d (ok r (by simp)),ih (fun a ha => ok a (by simp [ha]))]

def Fits (l : Label n) (rs : List Bundle) (t d : ℕ) :=
  billed rs (n-1) l.part.i t d * t.factorial * 2^l.exponent * 2^245 ≤
    (l.part.V.coeff (l.part.N-t)).coeff d * l.part.scale * 33 *
      2^672 * ((n-1).factorial * 512^(n-1))

theorem price_eq (l : Label n) (t d : ℕ) :
    l.segment.price t d * t.factorial * 2^l.exponent * 2^245 =
      ((l.part.V.coeff (l.part.N-t)).coeff d : ℚ) * l.part.scale * 33 := by
  have fact : (t.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos t).ne'
  have nz : (2:ℚ)^l.exponent ≠ 0 := by positivity
  dsimp only [Segment.price,Label.segment]
  rw [mul_assoc _ _ (t.factorial : ℚ),div_mul_cancel₀ _ fact,div_div_eq_mul_div,
    mul_assoc _ _ ((2:ℚ)^l.exponent),div_mul_cancel₀ _ nz]
  ring

theorem raw_price (l : Label n) (rs : List Bundle) (t d : ℕ)
    (ok : ∀ r ∈ rs, r.a ≤ n-1) (fit : Fits l rs t d) :
    raw rs l.part.i t d ≤ l.segment.price t d * 2^672 := by
  have pos : 0 < Bundle.unit (n-1) :=
    mul_pos (by exact_mod_cast Nat.factorial_pos _) (by positivity)
  apply le_of_mul_le_mul_right _ pos
  rw [raw_eq rs _ _ _ _ ok]
  have f : (0:ℚ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  apply le_of_mul_le_mul_right _ f
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < 2^l.exponent)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < 2^245)
  have h := Nat.cast_le (α := ℚ) |>.mpr fit
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  refine h.trans_eq ?_
  rw [← price_eq]
  unfold Bundle.unit
  ring

#print axioms raw_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth

import Uniform2752LargeFirstRow

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Miss := Finset (Fin 4)

def must (forced : Option (Fin 4)) := if forced.isSome then 1 else 0

def denominator (w c m : ℕ) (forced : Option (Fin 4)) :=
  w * (16*w)^(c+m) * 4096^(m-must forced) * (m-must forced).factorial

def roundLaw (a d : ℕ) : ℚ :=
  (((a * 2^320 + (d-1)) / d : ℕ) : ℚ) / 2^320

theorem roundLaw_ge (a d : ℕ) (hd : 0 < d) : (a : ℚ) / d ≤ roundLaw a d := by
  have h : a * 2^320 ≤ ((a * 2^320 + (d-1)) / d) * d := by
    have r := Nat.mod_lt (a * 2^320 + (d-1)) hd
    have eq := Nat.mod_add_div (a * 2^320 + (d-1)) d
    rw [Nat.mul_comm d] at eq
    omega
  rw [roundLaw,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

structure Law where
  words : ℕ
  positive : 0 < words
  price : Fin 8 → ℕ
  support : Finset (Fin 4)
  count : Option (Fin 4) → Fin 34 → Fin 34 → ℕ → Miss → ℕ

namespace Law

def feasible (L : Law) (forced : Option (Fin 4)) (i j : FirstState) (m : Fin 15) :=
  must forced ≤ m.val ∧ j.1.val ≤ i.1.val + m.val ∧
    (∀ z, forced = some z → z ∈ L.support) ∧ (L.support = ∅ → m.val = 0)

def pay (L : Law) (forced : Option (Fin 4)) (i j : FirstState) (m : Fin 15) (D : Miss) :=
  if L.feasible forced i j m then
    (((L.price i.2 - i.1.val).descFactorial (m.val-must forced) : ℕ) : ℚ) *
    roundLaw (L.count forced i.1 j.1 (m.val-must forced) D)
      (denominator L.words i.1.val m.val forced)
  else 0

theorem nonneg (L : Law) (f : Option (Fin 4)) (i j : FirstState) (m : Fin 15) (D : Miss) :
    0 ≤ L.pay f i j m D := by
  unfold pay
  split
  · unfold roundLaw
    positivity
  · exact le_rfl

theorem force_zero (L : Law) (x : Fin 4) (i j : FirstState) (D : Miss) :
    L.pay (some x) i j 0 D = 0 := by
  simp [pay,feasible,must]

theorem force_den (w c m : ℕ) (x : Fin 4) :
    denominator w c (m+1) (some x) = w * (16*w)^(c+m+1) * 4096^m * m.factorial := by
  simp [denominator,must,Nat.add_assoc]

end Law

#print axioms roundLaw_ge
#print axioms Law.force_zero
#print axioms Law.force_den
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover

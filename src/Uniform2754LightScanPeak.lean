import Uniform2754LightLiveLastFit

/-! UNTESTED. Keep the running ceiling when the new numerator fits.
Only a new maximum needs a quotient. Disabled positions carry no price. -/
namespace Uniform2754.LightLiveFit

def raisePeak (a s v : Nat) :=
  if s = 0 ∨ v ≤ a*s then a else need s v

theorem raisePeak_eq (a s v : Nat) :
    raisePeak a s v = max a (need s v) := by
  by_cases zero : s = 0
  · simp [raisePeak, need, zero]
  have fits : need s v ≤ a ↔ v ≤ a*s := by
    rw [need, if_neg zero, ← Nat.lt_succ_iff,
      Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero zero), Nat.succ_mul]
    omega
  unfold raisePeak
  split
  · rename_i h
    exact (Nat.max_eq_left (fits.mpr (h.resolve_left zero))).symm
  · rename_i h
    have lt : ¬ need s v ≤ a := fun hit => h (Or.inr (fits.mp hit))
    exact (Nat.max_eq_right (by omega : a ≤ need s v)).symm

def scanPeak (skip : Nat → Bool) (s v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let a := scanPeak skip s v n
    if skip n then a else raisePeak a (s n) (v n)

theorem scanPeak_eq (skip : Nat → Bool) (s v : Nat → Nat) (n : Nat) :
    scanPeak skip s v n = maxTo (fun j => if skip j then 0 else need (s j) (v j)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scanPeak, maxTo, ih]
    cases h : skip n <;> simp [h, raisePeak_eq]

#print axioms scanPeak_eq
end Uniform2754.LightLiveFit

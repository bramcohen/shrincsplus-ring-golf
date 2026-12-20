import Uniform2754CarrierRawRow

/-! Recover the terminal integer and demand group from the reversed
factorial coefficient list used by the day-32 rank calculation. -/
namespace Uniform2754.CarrierDerivative

def terminalWord (code y : ℕ) :=
  let w := code / 2^(64*y)
  w%2^53 * 2^(w/2^53%2048)

def demandGroup (y : ℕ) := if y ≤ 5 then 0 else if y ≤ 12 then 1 else 2

def reversed (f : ℕ → ℕ) (n : ℕ) :=
  Nat.rec (motive:=fun _ => List ℕ) [] (fun y xs => f y :: xs) n

theorem reversed_read (f : ℕ → ℕ) (H y : ℕ) (hy : y ≤ H) :
    (reversed f (H+1))[H-y]? = some (f y) := by
  induction H with
  | zero =>
    have : y = 0 := by omega
    subst y
    rfl
  | succ H ih =>
    change (f (H+1) :: reversed f (H+1))[H+1-y]? = _
    by_cases e : y=H+1
    · subst y
      rw [Nat.sub_self]
      rfl
    · rw [show H+1-y = (H-y)+1 by omega,List.getElem?_cons_succ,ih (by omega)]

def terminalCoeffs (H g code : ℕ) :=
  reversed (fun y => if g = demandGroup y then
    terminalWord code y * y.factorial * 256^(H-y) else 0) (H+1)

theorem terminal_read (H g code y : ℕ) :
    unscale H (terminalCoeffs H g code) y =
      if y ≤ H ∧ g = demandGroup y then (terminalWord code y : ℚ) else 0 := by
  by_cases hy : y ≤ H
  · rw [unscale,if_pos hy,terminalCoeffs,reversed_read _ _ _ hy,Option.getD_some]
    by_cases hg : g = demandGroup y
    · rw [if_pos hg,if_pos ⟨hy,hg⟩,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
        mul_assoc]
      have h : unitAt H y ≠ 0 := by
        unfold unitAt
        exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero y) (pow_ne_zero _ (by norm_num))
      exact mul_div_cancel_right₀ _ h
    · simp [hg]
  · simp [unscale,hy]

#print axioms terminal_read
end Uniform2754.CarrierDerivative

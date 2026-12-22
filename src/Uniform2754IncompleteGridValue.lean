import Uniform2754IncompleteGridRoot
namespace Uniform2754.GridCalc
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open IncompleteRows (Roots lowerNode upperNode)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

variable {p x y : Price}

theorem amount_pow (x : Price) (n : ℕ) : amount (power x n) = amount x ^ n := by
  simp [amount,power,div_pow]

theorem amount_mul (x y : Price) : amount (mul x y) = amount x * amount y := by
  simp [amount,mul,div_mul_div_comm]

theorem amount_le (hx : 0 < x.2) (hy : 0 < y.2) (ok : le x y = true) :
    amount x ≤ amount y := by
  have h : x.1*y.2 ≤ y.1*x.2 := of_decide_eq_true ok
  unfold amount
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem amount_chord (r : ℕ) (hp : 0 < p.2) (hx : 0 < x.2) (hy : 0 < y.2)
    (ok : chord r p x y = true) :
    let l := lowerNode r
    let b := upperNode r
    let w := 8*(r-1)-r*l
    let m := r*(b-l)
    amount p ^ m ≤ amount x ^ (m-w) * amount y ^ w := by
  dsimp only
  rw [←amount_pow,←amount_pow,←amount_pow,←amount_mul]
  apply amount_le _ _ ok <;> simp only [power,mul] <;> positivity

#print axioms amount_chord
end
end Uniform2754.GridCalc

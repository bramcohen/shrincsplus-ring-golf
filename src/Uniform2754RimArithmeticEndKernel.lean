import Uniform2754RimArithmeticCenter
import Uniform2754RimArithmeticEndPolar

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

theorem polar_sub (n : ℕ) (g : List Bool → ℕ) (m : ℤ) :
    m * (((polar n false g:ℕ):ℤ) - ((polar n true g:ℕ):ℤ)) =
      selections n (fun p => m * (g p:ℤ)) := by
  induction n generalizing g with
  | zero => simp [polar,selections]
  | succ n ih =>
    rw [selections,← ih (fun p => g (false::p)),← ih (fun p => g (true::p))]
    simp only [polar,Bool.not_false,Bool.not_true,Nat.cast_add]
    ring

def centerBy (bank : List Bool → List (ℕ × ℕ × ℕ)) (c : ℕ) (odd : Bool) : ℕ :=
  polar 4 odd (fun p =>
    ((bank p).map fun z => z.2.2 * (z.1 + z.2.1 * 2^1300)^c).sum)

def centerDigit (c i e o : ℕ) : ℤ :=
  (32400:ℤ)^(78-c) *
    (((e / (2^1300)^i % (2^1300) : ℕ) : ℤ) - ((o / (2^1300)^i % (2^1300) : ℕ) : ℤ))

theorem centerDigit_eq (bank : List Bool → List (ℕ × ℕ × ℕ))
    (hb : ∀ (p : List Bool) (g : ℕ → ℕ → ℕ),
      ((bank p).map fun z => z.2.2 * g z.1 z.2.1).sum =
        (words.map fun z => z.2 * g (a (blank p) z.1) (b (blank p) z.1)).sum)
    (c i : ℕ) (hc : c ≤ 78) :
    centerDigit c i (centerBy bank c false) (centerBy bank c true) = centerKernel c i := by
  have ep (odd : Bool) :
      centerBy bank c odd = polar 4 odd (fun p => packedRanks (blank p) c 0 (2^1300)) := by
    unfold centerBy
    apply congrArg (polar (R:=ℕ) 4 odd)
    funext p
    simpa only [packedRanks,pow_zero,mul_one] using
      hb p (fun u v => (u+v*2^1300)^c)
  have hl (p : List Bool) : (blank p).length = p.length := by simp [blank]
  rw [centerDigit,ep,ep,polar_digit blank hl c i hc,polar_digit blank hl c i hc,polar_sub]
  simp only [centerKernel,poolPoly_coeff,kernel,Nat.sub_zero,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]

#print axioms centerDigit_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

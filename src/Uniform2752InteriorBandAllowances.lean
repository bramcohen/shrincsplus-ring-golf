import Uniform2752InteriorBandFramePayment

/-! First-root allowances at lags 10 through 19. The compulsory
exit unit is charged separately from the marker quote. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame
open BandSites
set_option autoImplicit false

def allowances (triple : Bool) : List (ℕ × ℕ) :=
  List.replicate 10 (0,1) ++
  if triple then [(7,1),(4,1),(3,1),(1,1)] ++ List.replicate 6 (0,1)
  else [(13,1),(36,1),(12027367,584073),(3528926,194691),(1277971,83439),
    (2776063,194691),(7841077,584073),(905,73),(4992,511),(3328,511)]

def allowance (triple : Bool) (n : ℕ) : ℚ :=
  let p := (allowances triple).getD n (0,1)
  (p.1 : ℚ) / p.2

def exitUnit (triple : Bool) (n : ℕ) : ℚ :=
  if 12 ≤ n ∧ n < (if triple then 14 else 18) then 1 else 0

theorem valid_allowances (triple : Bool) :
    (allowances triple).length = 20 ∧ ∀ p ∈ allowances triple, 0 < p.2 := by
  cases triple <;> decide +kernel

theorem allowance_eq (triple : Bool) (n : ℕ) (lo : 10 ≤ n) (hi : n ≤ 19) :
    allowance triple n =
      (if triple then tripleDirect n else direct n + 26 * Columns.rho n) + exitUnit triple n := by
  cases triple <;> interval_cases n <;> decide +kernel

theorem allowance_quote (f : Frame) (triple : Bool) (b : Site)
    (lo : 10 ≤ f.offset b) (hi : f.offset b ≤ 19) :
    allowance triple (f.offset b) = f.quote triple b + exitUnit triple (f.offset b) :=
  allowance_eq triple _ lo hi

#print axioms allowance_quote
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame

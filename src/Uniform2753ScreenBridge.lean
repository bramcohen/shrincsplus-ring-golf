import Uniform2753Bridge
set_option autoImplicit false

/-! The screened search quotas in the form of `Uniform2753.Bridge`: the new accepted counts
(`screenNS`), rejection numerators (`screenQ`) and search ratios (`screenSR`) of the four layers
(`Uniform2753R1Guard.md`, table), with `newNX`, `newCT`, `offers`, `loss` unchanged. `gates` and
`checks` are restated for them by the same kernel evaluation. `rate_check` is the script check
`(1/2^b + (q/10^7)^14) * (2^b - 1) ≤ 1` of `Uniform2753R1Audit.py` (function `retry`, lines 28-30)
for `b = 19, 23, 28, 34`; it follows from the last two conjuncts of `screen_checks`
(`rate ≤ pL`, `pL * (2^B - 1) ≤ 1`), which is where the screened `Bridge.rate` / `Bridge.checks`
premise is discharged. -/
namespace Uniform2753.Bridge
open Alt131 Alias29.SearchCost
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000

def screenNS : ℕ → ℕ
  | 0 => 3276526144358588275813014649465837
  | 1 => 3127270784207558939199338161207618
  | 2 => 3124360516055023266339040816760370
  | _ => 3141662660077027915844630148661146
def screenQ : ℕ → ℕ | 0 => 3582 | 1 => 20989 | 2 => 3424 | _ => 21809
def screenSR : ℕ → ℕ | 0 => 11867760575 | 1 => 11974504509 | 2 => 11976707271 | _ => 11963683173

def screenChance (i : ℕ) : ℚ := ((KH * screenNS i : ℕ) : ℚ) / 2^144
def screenSkip (i : ℕ) : ℕ := S - (KH * screenNS i * S / 2^144)
def screenTape (i : ℕ) : ℚ := (pwU (screenSkip i) 22 (offers i) : ℚ) / S
def screenReject (i : ℕ) : ℚ := ((newNX i - screenNS i : ℕ) : ℚ) / newNX i
def screenRate (i : ℕ) : ℚ := 1/2^(B i) + (screenQ i / 10^7)^14

theorem screen_gates : ∀ i < 4,
    0 < screenNS i ∧ screenNS i ≤ newNX i ∧
    KH * newNX i * newCT i < 2^144 ∧
    0 < 1-ZR*(1-screenChance i) ∧
    ZR*screenChance i ≤ (screenSR i / 10^10)*(1-ZR*(1-screenChance i)) := by decide +kernel

theorem screen_checks : ∀ i < 4,
    screenChance i ≤ 1 ∧ (1-screenChance i)*S ≤ screenSkip i ∧ offers i < 2^22 ∧
    loss i + screenTape i + (screenReject i)^14 ≤ screenRate i ∧
    screenRate i ≤ pL i ∧ pL i * ((2^B i-1 : ℕ) : ℚ) ≤ 1 := by decide +kernel

/-- The script's bit counts of the four layers. -/
def bits : ℕ → ℕ | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34

theorem bits_eq : ∀ i < 4, bits i = B i := by decide +kernel

/-- The check `(1/2^b + (q/10^7)^14)(2^b - 1) ≤ 1` of the script, four instances. -/
theorem rate_check : ∀ i < 4,
    (1/2^(bits i) + ((screenQ i : ℚ)/10^7)^14) * ((2^(bits i) : ℚ) - 1) ≤ 1 := by
  decide +kernel

/-- The same check from `screen_checks`: it is implied by `rate ≤ pL` and `pL * (2^B - 1) ≤ 1`. -/
theorem rate_check_of_checks {i : ℕ} (hi : i < 4) :
    screenRate i * ((2^B i - 1 : ℕ) : ℚ) ≤ 1 := by
  obtain ⟨-, -, -, -, h, h'⟩ := screen_checks i hi
  have hn : (0 : ℚ) ≤ ((2^B i - 1 : ℕ) : ℚ) := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_right h hn).trans h'

#print axioms screen_gates
#print axioms screen_checks
#print axioms rate_check
#print axioms rate_check_of_checks
end
end Uniform2753.Bridge

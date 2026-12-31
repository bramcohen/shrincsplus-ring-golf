import Alias29ContactsPairLastTerms
import Alias29ContactsPairLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1750000
set_option maxRecDepth 10800
variable (w : Window) (q : ℕ)
def totalInt (i j : Bool) : ℤ :=
 if i then pairInteger w q * (finalInt w q true true + finalInt w q true false)
 else if j then (2048:ℤ)^2 * (finalInt w q false true + finalInt w q false false) else 0
def totalDen : ℕ := 2048^2 * (baseEnd^q * 1020^2) * 2
theorem totalEq (h : validState w q) (i j : Bool) :
  terminal q i j w = (totalInt w q i j:ℚ)/totalDen q := by
 simp only [terminal,avg,Fintype.sum_bool,Fintype.card_bool,totalInt,totalDen,
  factorInteger,terminalInt w q h,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.cast_ite,Int.cast_mul,
  Int.cast_pow,Int.cast_add,Int.cast_ofNat,Int.cast_zero]
 cases i <;> cases j <;> norm_num <;> ring
theorem terminalQuote (h : validState w q) (i j : Bool) (s a : ℕ) (l : 0<s)
  (v : totalInt w q i j * (s:ℤ) ≤ (a:ℤ)*totalDen q) :
  terminal q i j w ≤ (a:ℚ)/s := by
 have e : 0 < totalDen q := by unfold totalDen baseEnd;positivity
 rw [totalEq w q h,div_le_div_iff₀ (by positivity) (by positivity)]
 exact_mod_cast v
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

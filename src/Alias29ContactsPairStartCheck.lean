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

def StartCheck (k : Fin 3) (q cut : ℕ) (B : ℕ → Bill) (seen : Bool) :=
  (∀ i j w, validState w q → totalInt w q i j * (2:ℤ)^192 ≤ (B 11 i j w:ℤ)*totalDen q) ∧
  (∀ b, b<11 → ∀ i j w, validState w q →
    rowNat (Event.width k) b q w i j (B (b+1)) cut ≤ B b i j w * rowDen (Event.width k) b q) ∧
  firstSum (Event.width k) q seen (B 0) ≤ proposed k.val q * (Event.width k)^q

theorem finalCheck (k : Fin 3) (cut : ℕ) (B : ℕ → Bill) (seen : Bool) (h : StartCheck k q cut B seen) :
    Checked k q seen := by
  apply ledgerBill cut B k seen _ h.2.2
  refine ⟨?_,h.2.1⟩
  intro i j w v
  apply terminalQuote w q v i j _ _ (by positivity)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.1 i j w v
#print axioms finalCheck
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

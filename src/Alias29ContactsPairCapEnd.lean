import Alias29ContactsPairCapMax
import Alias29ContactsPairCapFactor
import Alias29ContactsPairCapGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Finset PhysicalRanks Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10500

def riseDiv (a d : ℕ) := (a+d-1)/d
theorem riseDiv_le (a d : ℕ) (h : 0<d) : a ≤ riseDiv a d * d := by
  have e := Nat.div_add_mod (a+d-1) d
  have z := Nat.mod_lt (a+d-1) h
  rw [riseDiv,mul_comm]
  omega

def capList (w : Window) (q : ℕ) (wide : Bool) :=
  if wide then broadRates (q-w.k) else endRates w q
def capMult (w : Window) (q : ℕ) (wide i j : Bool) :=
  if i then (if wide then 64*(q-w.k)*(q-w.k-1) else (pairInteger w q).toNat)
  else if j then 2048^2 else 0
def endVal (k g : ℕ) (i : Bool) (L : List ℕ) : ℚ :=
  (g:ℚ)/2048^2 * ((chargeInt k i L 0:ℚ)/chargeDen L)
def guardBill (q s : ℕ) (wide : Bool) : Bill := fun i j w =>
  let L := capList w q wide
  let g := capMult w q wide i j
  riseDiv (g*chargeInt w.k i L 0*s) (2048^2*chargeDen L)

theorem guardBillFlat (q s : ℕ) : flat (guardBill q s) := by intro i j w; rfl

theorem capMultLe (w : Window) (q : ℕ) (h : validState w q) (i j : Bool) :
    capMult w q false i j ≤ capMult w q true i j := by
  cases i
  · exact le_rfl
  have z := (pairBounds w q h).2
  have e : (((q-w.k:ℕ):ℤ)-1) ≤ ((q-w.k-1:ℕ):ℤ) := by omega
  have a := z.trans (mul_le_mul_of_nonneg_left e (by positivity))
  have v := (pairBounds w q h).1
  change (pairInteger w q).toNat ≤ 64*(q-w.k)*(q-w.k-1)
  have u : pairInteger w q ≤ ((64*(q-w.k)*(q-w.k-1):ℕ):ℤ) := by exact_mod_cast a
  omega

theorem tailLe (w : Window) (q : ℕ) (i : Bool) (h : validState w q) :
    (chargeInt w.k i (endRates w q) 0 : ℚ)/chargeDen (endRates w q) ≤
      (chargeInt w.k i (broadRates (q-w.k)) 0 : ℚ)/chargeDen (broadRates (q-w.k)) := by
  rw [←loopInt _ _ _ (endRatesOK w q),←loopInt _ _ _ (broadRatesOK _)]
  exact raiseTail (risingCell _ _) _ _ h _

theorem capEnd (w : Window) (q : ℕ) (h : validState w q) (wide i j : Bool) :
    terminal q i j w ≤ endVal w.k (capMult w q wide i j) i (capList w q wide) := by
  have z := capGuard w q h i j (pairBounds w q h).1
  have v : terminal q i j w ≤ endVal w.k (capMult w q false i j) i (endRates w q) := by
    apply z.trans_eq
    unfold endVal capMult capNum capDen
    cases i <;> cases j <;> simp <;> ring
  cases wide
  · exact v
  exact v.trans (mul_le_mul (div_le_div_of_nonneg_right (Nat.cast_le.mpr (capMultLe w q h i j)) (by norm_num))
    (tailLe w q i h) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (by norm_num)))

theorem endChecked (q s : ℕ) (hs : 0<s) (wide i j : Bool) (w : Window) (h : validState w q) :
    totalInt w q i j * (s:ℤ) ≤ (guardBill q s wide i j w:ℤ)*totalDen q := by
  have z : 0 < totalDen q := by unfold totalDen baseEnd;positivity
  let L := capList w q wide
  let g := capMult w q wide i j
  have y : 0<2048^2 * (chargeDen L:ℚ) := by have := chargePos L;positivity
  have v := riseDiv_le (g*chargeInt w.k i L 0*s) (2048^2*chargeDen L)
    (Nat.mul_pos (by decide) (chargePos L))
  have l : terminal q i j w ≤ (guardBill q s wide i j w:ℚ)/s := by
    apply (capEnd w q h wide i j).trans
    rw [endVal,div_mul_div_comm,div_le_div_iff₀ y (by positivity)]
    exact_mod_cast v
  rw [totalEq w q h,div_le_div_iff₀ (by positivity) (by positivity)] at l
  exact_mod_cast l
#print axioms endChecked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

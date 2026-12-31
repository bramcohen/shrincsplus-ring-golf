import Alias29ContactsPairCapNat
import Alias29ContactsPairPackedCheck
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Finset PhysicalRanks Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
def capNum (w : Window) (q : ℕ) (i j : Bool) :=
 if i then (pairInteger w q).toNat * chargeInt w.k true (endRates w q) 0
 else if j then 2048^2 * chargeInt w.k false (endRates w q) 0 else 0
def capDen (w : Window) (q : ℕ) := 2048^2 * chargeDen (endRates w q)
theorem capGuard (w : Window) (q : ℕ) (h : validState w q) (i j : Bool)
  (v : 0 ≤ pairInteger w q) :
  terminal q i j w ≤ (capNum w q i j : ℚ)/capDen w q := by
 have p := capPrice w q h i
 simp only [terminal,avg,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat,
  capNum,capDen,factorInteger]
 cases i
 · cases j
   · simp
   simp only [Bool.false_eq_true,if_false,if_true,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
   exact p.trans_eq (by ring)
 have cv : ((pairInteger w q).toNat:ℚ) = (pairInteger w q:ℚ) := by
  rw [←Int.cast_natCast, Int.toNat_of_nonneg v]
 simp only [if_true,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,cv]
 have a : (0:ℚ) ≤ pairInteger w q := by exact_mod_cast v
 have z := mul_le_mul_of_nonneg_left p (div_nonneg a (by norm_num : (0:ℚ) ≤ 2048^2))
 exact le_trans (le_of_eq (by ring)) (z.trans_eq (by ring))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

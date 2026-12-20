import Uniform2754HighSourceOrderedEventOrdPinCombine
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.Packed
open Finset
set_option maxRecDepth 4000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000

/-- A scalar and a single possible mark, already scaled by 2^144. -/
def factor (e w d : ℕ) := e*2^32 + ((e*w) <<< (608*d))

theorem constant_field {v : ℕ} (hv : v < base) (i : ℕ) :
    field v i = if i = 0 then v else 0 := by
  cases i with
  | zero => simp [field,get,Nat.mod_eq_of_lt hv]
  | succ i =>
    have hh : v < base^(i+1) := hv.trans_le (Nat.le_self_pow (Nat.succ_ne_zero i) _)
    simp [field,get,Nat.div_eq_of_lt hh]

theorem factor_field {e w d : ℕ} (he : e < 2^128) (hw : w < 2^64) (hd : 0 < d) (i : ℕ) :
    field (factor e w d) i = if i = 0 then e*2^32 else if i = d then e*w else 0 := by
  have he' : e*2^32 < base := by unfold base; omega
  have hw' : e*w < base := by
    exact (Nat.mul_le_mul he.le hw.le).trans_lt (by decide)
  have hf : factor e w d = e*2^32 + base^d*(e*w) := by
    rw [factor,Nat.shiftLeft_eq,base,pow_mul,mul_comm (e*w)]
  rw [hf,field,get]
  rcases lt_or_ge i d with hi|hi
  · rw [← Nat.mod_mul_right_div_self,← pow_succ]
    have hp : base ≤ base^(i+1) := Nat.le_self_pow (by omega) _
    have h : base^d = base^(i+1)*base^(d-(i+1)) := by
      rw [← pow_add,Nat.add_sub_of_le (by omega)]
    rw [h,mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (he'.trans_le hp),
      if_neg (ne_of_lt hi)]
    by_cases hz : i = 0
    · simp [hz]
    · rw [if_neg hz,Nat.div_eq_of_lt (he'.trans_le (Nat.le_self_pow hz _))]
  · have he'' : e*2^32 < base^d := he'.trans_le (Nat.le_self_pow (by omega) _)
    rw [if_neg (show i ≠ 0 by omega)]
    have hp : base^i = base^d * base^(i-d) := by rw [← pow_add,Nat.add_sub_of_le hi]
    rw [hp,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by exact pow_pos (by decide) d),
      Nat.div_eq_of_lt he'',zero_add]
    simpa only [Nat.sub_eq_zero_iff_le,show i ≤ d ↔ i = d by omega,field,get] using
      constant_field hw' (i-d)

theorem factor_small {e w d : ℕ} (he : e < 2^128) (hw : w < 2^64) (hd : 0 < d) :
    Small (factor e w d) := by
  intro i _
  rw [factor_field he hw hd]
  have h : e*w ≤ 2^192 := (Nat.mul_le_mul he.le hw.le).trans (by decide)
  split_ifs <;> omega

#print axioms factor_small
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.Packed

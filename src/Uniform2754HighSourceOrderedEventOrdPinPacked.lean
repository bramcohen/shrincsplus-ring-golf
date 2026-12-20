import Uniform2754HighSourceOrderedEventOrdPinConvolution
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.Packed
open Finset
set_option maxRecDepth 4000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000

variable {r x y n : ℕ}

theorem add_lower (hr : 0 < r) (h : get r x n + get r y n + 2 < r) :
    get r x n + get r y n ≤ get r (x+y) n := by
  have hf : x % r^(n+1) + y % r^(n+1) < r^(n+1) := by
    refine (Nat.add_le_add (bounds hr x n).2 (bounds hr y n).2).trans_lt ?_
    rw [← mul_add,pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hr n)
  rw [show get r (x+y) n = (x+y) / r^n % r from rfl,← Nat.mod_mul_right_div_self,← pow_succ,Nat.add_mod,Nat.mod_eq_of_lt hf,
    Nat.le_div_iff_mul_le (pow_pos hr n),mul_comm,mul_add]
  exact Nat.add_le_add (bounds hr x n).1 (bounds hr y n).1

def base : ℕ := 2^608
def field (x i : ℕ) := get base x i

theorem field_bits (x i : ℕ) : field x i = (x >>> (608*i)) % 2^608 := by
  rw [Nat.shiftRight_eq_div_pow,field,get,base,pow_mul]

theorem field_and (x y i : ℕ) : field (x &&& y) i = field x i &&& field y i := by
  simp only [field_bits,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem field_shr (x i : ℕ) : field (x >>> 256) i % 2^352 = field x i / 2^256 := by
  rw [field_bits,field_bits,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,mul_comm,
    show (2:ℕ)^608 = 2^256 * 2^352 by decide,
    Nat.mod_mul_right_div_self,Nat.mod_mul_left_mod]
  rw [Nat.div_div_eq_div_mul]

theorem field_kept (x mask i : ℕ) (hm : field mask i = 2^352-1) :
    field ((x >>> 256) &&& mask) i = field x i / 2^256 := by
  rw [field_and,hm,Nat.and_two_pow_sub_one_eq_mod,field_shr]

theorem field_bound {x mask i : ℕ} (h : x &&& mask = x) (hm : field mask i ≤ 2^192) :
    field x i ≤ 2^192 := by
  calc
    _ = field (x &&& mask) i := by rw [h]
    _ ≤ _ := by rw [field_and,Nat.and_comm]; exact Nat.and_le_left.trans hm

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.Packed

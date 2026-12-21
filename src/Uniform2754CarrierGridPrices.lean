import Uniform2754CarrierGridWords
import Uniform2754CarrierGridCheck

namespace Uniform2754.CarrierGrid
open Alias29.Radix
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2048

theorem price_lt (v : ℕ) : price v < 2^1664 := by
  have h : v % 1024 < 2^10 := Nat.mod_lt _ (by decide)
  have g := Nat.mod_lt (v / 1024) (by decide : 0 < 1024)
  exact (Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < 2^((v/1024)%1024))).trans_le
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))

theorem prices_unpack (n v i : ℕ) (hi : i < n) :
    unpack (2^1664) (prices n v) i = priceAt v i := by
  induction n generalizing v i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [prices,unpack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (price_lt _),
          priceAt,pow_zero,Nat.div_one]
    | succ i =>
      rw [prices,unpack,Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt (price_lt _),zero_add,ih _ _ (by omega),priceAt,priceAt,
          Nat.div_div_eq_div_mul,pow_succ' (2^20 : ℕ) i]

#print axioms prices_unpack
end Uniform2754.CarrierGrid

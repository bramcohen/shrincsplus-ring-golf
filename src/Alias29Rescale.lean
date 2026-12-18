import Alias29Radix
namespace Alias29.Radix
open Finset
set_option maxHeartbeats 2500000
def mask (bits n s : ℕ) := encode (2^bits) n (fun _ => 2^(bits-s)-1)
def rescale (bits n s x : ℕ) := (x >>> s) &&& mask bits n s
theorem field (R x i : ℕ) : unpack R x i = x / (R^i) % R := by
  induction i generalizing x with
  | zero => simp [unpack]
  | succ i ih => rw [unpack,ih,Nat.div_div_eq_div_mul,pow_succ']
theorem maskEntry (bits n s i : ℕ) (hi : i < n) :
    unpack (2^bits) (mask bits n s) i = 2^(bits-s)-1 := by
  apply extract _ (by positivity) _ _ _ _ hi
  intro j _
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le bits s)
  exact lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) h
theorem rescaleEntry (bits n s x i : ℕ) (hs : s ≤ bits) (hi : i < n) :
    unpack (2^bits) (rescale bits n s x) i = unpack (2^bits) x i / 2^s := by
  have h := maskEntry bits n s i hi
  rw [field,← pow_mul,← Nat.shiftRight_eq_div_pow] at h
  rw [rescale,field,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,
    Nat.and_mod_two_pow,h,Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.sub_le bits s)),← Nat.shiftRight_add,
    Nat.add_comm s,Nat.shiftRight_add,field,← pow_mul,← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow _ s]
  simp only [Nat.shiftRight_eq_div_pow]
  exact ((show ∀ z : ℕ, z % (2^bits) / 2^s = z / 2^s % 2^(bits-s) from by
    intro z
    simpa only [← pow_add,Nat.add_sub_of_le hs] using
      Nat.mod_mul_right_div_self z (2^s) (2^(bits-s))) _).symm

theorem shiftEntry (bits x i offset : ℕ) :
    unpack (2^bits) (x >>> (bits*offset)) i = unpack (2^bits) x (offset+i) := by
  rw [field,field,pow_add,Nat.shiftRight_eq_div_pow,pow_mul,Nat.div_div_eq_div_mul]
theorem clipEntry (R x n i : ℕ) (hi : i < n) :
    unpack R (x % R^n) i = unpack R x i := by
  rw [field,field]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n from hi)
  rw [hd,add_assoc,pow_add,Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))
#print axioms rescaleEntry
end Alias29.Radix

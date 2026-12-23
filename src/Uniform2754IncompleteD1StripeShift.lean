import Uniform2754IncompleteD1StripeMask

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (Below shiftDigit keepBelow)

/-- Advance the count and mask the source first to avoid crossing row boundaries. -/
def freshShift (w t n a x : ℕ) :=
  (x &&& stripeMask w t n (fun c => decide (c+a < t))) <<< (a*w)

theorem freshRead {w t n d c : ℕ} (hw : 0 < w) (hd : d < n) (hc : c < t) (a x : ℕ) :
    digit w (d*t+c) (freshShift w t n a x) =
      if a ≤ c then digit w (d*t+(c-a)) x else 0 := by
  have rowMod (u v : ℕ) : (u*t+v)%t = v%t := by rw [Nat.mul_comm u t,Nat.mul_add_mod]
  have ht : 0 < t := by omega
  have h := Nat.mul_le_mul_right t (show d+1 ≤ n from hd)
  rw [Nat.succ_mul] at h
  rw [freshShift,shiftDigit]
  by_cases le : a ≤ c
  · rw [if_pos le,if_pos (by omega),show d*t+c-a = d*t+(c-a) by omega,
      stripeKeep hw ht,rowMod,Nat.mod_eq_of_lt (by omega : c-a < t)]
    simp only [decide_eq_true_eq]
    rw [if_pos (by omega)]
  rw [if_neg le]
  split
  next hle =>
    rw [stripeKeep hw ht]
    simp only [decide_eq_true_eq]
    apply if_neg
    rintro ⟨_,fits⟩
    have small : a < t := by omega
    cases d with
    | zero => simp at hle; omega
    | succ d =>
      rw [Nat.succ_mul,show d*t+t+c-a = d*t+(t+c-a) by omega,
        rowMod,Nat.mod_eq_of_lt (by omega : t+c-a < t)] at fits
      omega
  rfl

theorem freshBelow {w t n a b x : ℕ} (src : Below w (2^b) x) :
    Below w (2^b) (freshShift w t n a x) :=
  (keepBelow src _).shift (by positivity) _

#print axioms freshRead
#print axioms freshBelow
end Uniform2754.D1.Fresh

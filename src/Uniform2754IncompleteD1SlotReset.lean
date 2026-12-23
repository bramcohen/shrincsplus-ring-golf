import Uniform2754IncompleteD1SlotNorm
import Uniform2754IncompleteD1RateDot

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (guard)

def resetRate (q h c : ℕ) :=
  if h ≤ c then (q-h).descFactorial (c-h) else 0

def slotReset (w q h x : ℕ) :=
  rateDot w (q+1) x (reverseRates w (q+1) (resetRate q h))

theorem resetRateLe {q h c : ℕ} (hc : c ≤ q) : resetRate q h c ≤ q.factorial := by
  unfold resetRate
  split
  next hh =>
    have eq := Nat.factorial_mul_descFactorial (by omega : c-h ≤ q-h)
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans
      (eq.le.trans (Nat.factorial_le (by omega : q-h ≤ q)))
  exact Nat.zero_le _

theorem slotResetEq {w q h b x : ℕ} (hw : 0 < w) (hb : b ≤ w)
    (src : guard w (q+1) b x = true)
    (cap : (q+1)*(q+1)*(2^b * q.factorial) < 2^w) :
    slotReset w q h x = ∑ c ∈ range (q+1), digit w c x * resetRate q h c := by
  exact rateDotEq _ hw hb src (by omega) cap fun _ hc => resetRateLe (by omega)

theorem slotResetNorm {w q h b x : ℕ} (hw : 0 < w) (hb : b ≤ w)
    (src : guard w (q+1) b x = true)
    (cap : (q+1)*(q+1)*(2^b * q.factorial) < 2^w)
    (v : ℕ → ℕ) (support : ∀ c < h, v c = 0)
    (entry : ∀ c ≤ q, digit w c x = slotNorm q c (v c)) :
    slotReset w q h x = slotNorm q h (∑ c ∈ range (q+1), v c) := by
  rw [slotResetEq hw hb src cap,slotNorm,mul_sum]
  apply sum_congr rfl
  intro c hc
  have le : c ≤ q := by have := mem_range.mp hc; omega
  rw [entry c le,resetRate]
  split
  next hh => rw [mul_comm,←resetNorm le hh]; rfl
  next hh => simp [support c (by omega)]

#print axioms slotResetNorm
end Uniform2754.D1.Fresh

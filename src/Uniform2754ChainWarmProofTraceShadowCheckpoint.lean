import Uniform2754ChainWarmProofTraceShadowDigits
import Mathlib.Tactic.Ring

namespace WarmCore.Intake.Shadow.Checkpoint

def start (M U : ℕ) :=
  let w := min M U
  w*(w+1)/2 + (U-w)*(w+1)

def address (d m M : ℕ) :=
  let U := d+m
  let w := min M U
  m + (w*(w+1)/2 + (U-w)*(M+1))

theorem address_start (d m M : ℕ) :
    address d m M = start M (d+m) + m := by
  unfold address start
  by_cases h : M ≤ d+m
  · simp [min_eq_left h, Nat.add_comm]
  · simp [min_eq_right (le_of_not_ge h), Nat.add_comm]

theorem start_next (M U : ℕ) :
    start M (U+1) = start M U + (min M U + 1) := by
  unfold start
  by_cases h : M ≤ U
  · simp only [min_eq_left h, min_eq_left (show M ≤ U+1 by omega),
      show U+1-M = U-M+1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · simp only [min_eq_right (show U+1 ≤ M by omega), min_eq_right (show U ≤ M by omega),
      Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    rw [show (U+1)*(U+1+1) = U*(U+1)+2*(U+1) by ring]
    omega

theorem start_mono (M : ℕ) {U V : ℕ} (h : U ≤ V) : start M U ≤ start M V := by
  induction V, h using Nat.le_induction with
  | base => exact le_rfl
  | succ V _ ih => rw [start_next]; omega

theorem address_lt {d m M U : ℕ} (hm : m ≤ M) (hu : d+m < U) :
    address d m M < start M U := by
  have h := start_mono M hu
  rw [start_next] at h
  rw [address_start]
  omega

theorem unique {d e m n M : ℕ} (hm : m ≤ M) (hn : n ≤ M)
    (he : address d m M = address e n M) : d = e ∧ m = n := by
  rcases lt_trichotomy (d+m) (e+n) with h|h|h
  · have := address_lt hm h
    rw [he, address_start] at this
    omega
  · rw [address_start, address_start, h] at he
    omega
  · have := address_lt hn h
    rw [← he, address_start] at this
    omega

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def words := total (fun k => total (fun i => total (fun g =>
  (if i > 0 then 2 else 1) * (if g > 0 then 2 else 1) *
    start (9-k) (29-(k+i+g))) 10) (10-k)) 10

set_option maxHeartbeats 3000000 in
theorem bytes : 3 * 4 * 4 * words = 9802320 := by decide +kernel

#print axioms bytes
#print axioms unique
end WarmCore.Intake.Shadow.Checkpoint

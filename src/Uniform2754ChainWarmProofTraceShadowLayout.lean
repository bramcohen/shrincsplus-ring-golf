import Uniform2754ChainWarmProofTraceShadowDigits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace WarmCore.Intake.Shadow.Layout

/-- A page fixes the stage and the five indices k,i,g,F,G. Within it,
D = t - (k+i+g), so the offset in the falling factorial basis is D-c.
Through stage two only D=c is needed. -/
def valid (stage D c C : ℕ) : Prop :=
  if stage ≤ 2 then c = D ∧ C = 0 else c ≤ min D 9 ∧ C ≤ min c 1

def start (stage D : ℕ) :=
  if stage ≤ 2 then D else if D ≤ 10 then D*D else 100+19*(D-10)

def position (stage D c C : ℕ) :=
  start stage D + if stage ≤ 2 then 0 else 2*c-1+C

theorem start_next (stage D : ℕ) :
    start stage (D+1) = start stage D + (if stage ≤ 2 then 1 else 2*min D 9+1) := by
  unfold start
  by_cases h : stage ≤ 2
  · simp [h]
  simp only [if_neg h]
  by_cases hd : D ≤ 9
  · rw [if_pos (show D+1 ≤ 10 by omega), if_pos (show D ≤ 10 by omega), min_eq_left hd]
    ring
  by_cases he : D = 10
  · subst D; decide
  rw [if_neg (show ¬ D+1 ≤ 10 by omega), if_neg (show ¬ D ≤ 10 by omega)]
  omega

theorem start_mono (stage : ℕ) {D E : ℕ} (h : D ≤ E) :
    start stage D ≤ start stage E := by
  induction E, h using Nat.le_induction with
  | base => exact le_rfl
  | succ E _ ih => rw [start_next]; omega

theorem position_range {stage D c C : ℕ} (h : valid stage D c C) :
    start stage D ≤ position stage D c C ∧ position stage D c C < start stage (D+1) := by
  rw [start_next]
  unfold valid at h
  unfold position
  split at h <;> split_ifs <;> omega

theorem unique {stage D c C E b A : ℕ}
    (h : valid stage D c C) (g : valid stage E b A)
    (eq : position stage D c C = position stage E b A) : D = E ∧ c = b ∧ C = A := by
  have hx := position_range h
  have hy := position_range g
  rcases lt_trichotomy D E with hlt|he|hgt
  · have : start stage (D+1) ≤ start stage E := start_mono stage hlt
    omega
  · subst E
    unfold valid at h g
    unfold position at eq
    split at h <;> split at g <;> split_ifs at eq <;> omega
  · have : start stage (E+1) ≤ start stage D := start_mono stage hgt
    omega

/-- Little-endian 32-bit words. The low twenty bits hold the mantissa.
The decoded natural is a numerator over a common denominator. -/
def word (page index : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight page (Nat.mul 32 index)) 4294967296

def decode (w : ℕ) : ℕ :=
  Nat.shiftLeft (Nat.mod w 1048576) (Nat.shiftRight w 20)

theorem word_eq (cs : List ℕ) (i : ℕ) (h : ∀ x ∈ cs, x < 2^32) :
    word (Bits.evalL (2^32) cs) i = cs.getD i 0 := by
  change ((Bits.evalL (2^32) cs >>> (32*i)) % 2^32) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  exact Bits.evalL_part _ (Nat.two_pow_pos _) cs i h

theorem decode_pair {m : ℕ} (hm : m < 2^20) (e : ℕ) :
    decode (m + 2^20 * e) = m * 2^e := by
  change ((m + 2^20 * e) % 2^20) <<< ((m + 2^20 * e) >>> 20) = _
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hm, Nat.zero_add,
    Nat.shiftLeft_eq]

theorem fits {m e : ℕ} (hm : m < 2^20) (he : e < 2^12) : m + 2^20 * e < 2^32 := by
  omega

/-- Full rectangular support includes unreachable zero coefficients.
The root spans all loads. The second and third stages can still carry
a large count inherited from the root. -/
def pageLength (stage k i g : ℕ) :=
  start stage (if stage < 2 then 1 else 29-(k+i+g))

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def stageWords (stage : ℕ) :=
  let L := if stage = 0 then 29 else 10
  total (fun k => total (fun i =>
    let top := if stage = 0 then 1 else if stage = 1 then 29-(k+i) else 10
    total (fun g =>
      (if stage > 0 ∧ i > 0 then 2 else 1) *
      (if stage > 1 ∧ g > 0 then 2 else 1) * pageLength stage k i g) top)
    (L-k)) L

set_option maxHeartbeats 3000000 in
theorem dense_bytes : 3 * 4 * total stageWords 7 = 23624100 := by decide +kernel

#print axioms dense_bytes
#print axioms unique
#print axioms word_eq
#print axioms decode_pair
end WarmCore.Intake.Shadow.Layout

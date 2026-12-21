import Uniform2754LightKronecker
import Uniform2754LightLaneOps

/-! UNTESTED. A balanced concatenation of profile words produces one
radix encoding. Depth seven suffices for all 65 q16 profiles. -/
namespace Uniform2754.LightSlotRuns
open Alias29.Radix Uniform2754.LightLaneOps Finset
set_option maxHeartbeats 1200000

/-- Specify the leaves and the two-child join separately so that callers
can use their own implementation of the tree. -/
theorem tree_encode (width : ℕ) (f : ℕ → ℕ) (tree : ℕ → ℕ → ℕ → ℕ)
    (empty : ∀ d j, tree d j 0 = 0)
    (one : ∀ d j, tree d j 1 = f j)
    (join : ∀ d j n, 1 < n → tree (d+1) j n =
      tree d j (n/2) + (tree d (j+n/2) (n-n/2) <<< (width*(n/2))))
    (d j n : ℕ) (hn : n ≤ 2^d) :
    tree d j n = encode (2^width) n (fun i => f (j+i)) := by
  induction d generalizing j n with
  | zero =>
    rw [pow_zero] at hn
    interval_cases n <;> simp [empty, one, encode]
  | succ d ih =>
    by_cases small : n ≤ 1
    · interval_cases n <;> simp [empty, one, encode]
    rw [pow_succ] at hn
    have splitEq := encode_split (2^width) (n/2) (n-n/2) (fun i => f (j+i))
    rw [Nat.add_sub_of_le (by omega : n/2 ≤ n)] at splitEq
    rw [join d j n (by omega), ih j (n/2) (by omega),
      ih (j+n/2) (n-n/2) (by omega), Nat.shiftLeft_eq, pow_mul, splitEq]
    simp only [Nat.add_assoc, Nat.mul_comm]

theorem encode_blocks (B L M : ℕ) (hL : 0 < L) (a : ℕ → ℕ → ℕ) :
    encode (B^L) M (fun m => encode B L (a m)) =
      encode B (L*M) (fun i => a (i/L) (i%L)) := by
  induction M with
  | zero => simp [encode]
  | succ M ih =>
    have last : encode B L (fun i => a ((L*M+i)/L) ((L*M+i)%L)) =
        encode B L (a M) := by
      unfold encode
      refine sum_congr rfl fun i hi => ?_
      have h := mem_range.mp hi
      change a ((L*M+i)/L) ((L*M+i)%L) * B^i = a M i * B^i
      rw [Nat.add_comm (L*M) i, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt h,
        Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    rw [Nat.mul_succ, encode_split B (L*M) L, last, ← ih]
    unfold encode
    rw [sum_range_succ, ← pow_mul B L M, Nat.mul_comm _ (B^(L*M))]

/-- Concatenation for an arbitrary number of fields per profile. -/
def fieldDigits (L M : ℕ) (a : ℕ → ℕ → ℕ) (i : ℕ) :=
  if i < L*M then a (i/L) (i%L) else 0

theorem fieldDigits_zero (L M : ℕ) (a : ℕ → ℕ → ℕ) (i : ℕ) (hi : L*M ≤ i) :
    fieldDigits L M a i = 0 := by
  rw [fieldDigits, if_neg (by omega)]

theorem runs_encode_at (L width M : ℕ) (hL : 0 < L) (a : ℕ → ℕ → ℕ) (f : ℕ → ℕ)
    (h : ∀ m < M, f m = encode (2^width) L (a m)) :
    encode (2^(L*width)) M f = encode (2^width) (L*M) (fieldDigits L M a) := by
  have eq : encode (2^(L*width)) M f =
      encode ((2^width)^L) M (fun m => encode (2^width) L (a m)) := by
    rw [Nat.mul_comm L width, pow_mul]
    unfold encode
    exact sum_congr rfl fun m hm =>
      congrArg (fun x => x * ((2^width)^L)^m) (h m (mem_range.mp hm))
  rw [eq, encode_blocks (2^width) L M hL a]
  unfold encode
  refine sum_congr rfl fun i hi => ?_
  change a (i/L) (i%L) * (2^width)^i = fieldDigits L M a i * (2^width)^i
  rw [fieldDigits, if_pos (mem_range.mp hi)]

#print axioms runs_encode_at

def runDigits (M : ℕ) (a : ℕ → ℕ → ℕ) (i : ℕ) :=
  if i < 81*M then a (i/81) (i%81) else 0

theorem runDigits_zero (M : ℕ) (a : ℕ → ℕ → ℕ) (i : ℕ) (hi : 81*M ≤ i) :
    runDigits M a i = 0 := by
  rw [runDigits, if_neg (by omega)]

theorem runs_encode (M : ℕ) (a : ℕ → ℕ → ℕ) (f : ℕ → ℕ)
    (h : ∀ m < M, f m = encode (2^352) 81 (a m)) :
    encode (2^(81*352)) M f = encode (2^352) (81*M) (runDigits M a) := by
  exact runs_encode_at 81 352 M (by decide) a f h

#print axioms tree_encode
#print axioms encode_blocks
#print axioms runs_encode

open Uniform2754.LightKronecker

/-- A uniform field maximum and the sum of the reversed weights bound
every product digit, including those crossing profile boundaries. -/
theorem field_guard (L M A g : ℕ) (hL : 0 < L) (a : ℕ → ℕ → ℕ) (c : ℕ → ℕ)
    (hc : ∀ i, L ≤ i → c i = 0)
    (ha : ∀ m < M, ∀ j < L, a m j ≤ A)
    (budget : (∑ i ∈ range L, c i) * A < 2^g) (r : ℕ) :
    conv c (fieldDigits L M a) r < 2^g := by
  have bound (j : ℕ) : fieldDigits L M a j ≤ A := by
    unfold fieldDigits
    split
    · rename_i hj
      have hm : j / L < M := (Nat.div_lt_iff_lt_mul hL).mpr (by rw [Nat.mul_comm M L]; exact hj)
      exact ha _ hm _ (Nat.mod_lt _ hL)
    · exact Nat.zero_le _
  have support : (∑ i ∈ range (r+1), c i) ≤ ∑ i ∈ range L, c i := by
    rcases le_total (r+1) L with small | large
    · exact sum_le_sum_of_subset_of_nonneg (range_mono small) (fun _ _ _ => Nat.zero_le _)
    · exact (sum_subset (f := c) (range_mono large) (fun i _ hi =>
        hc i (by simpa using hi))).symm.le
  rw [conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine lt_of_le_of_lt ?_ ((Nat.mul_le_mul_right A support).trans_lt budget)
  rw [sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left (c i) (bound (r-i))

#print axioms field_guard

end Uniform2754.LightSlotRuns
